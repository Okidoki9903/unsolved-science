#!/usr/bin/env python3
"""
SGAI-DDR: a fixed-seed benchmark for "putting the smarts into the smart grid".

Scope
-----
This module operationalises one of the seventeen AI challenges enumerated in

    S. D. Ramchurn, P. Vytelingum, A. Rogers, N. R. Jennings,
    "Putting the 'smarts' into the smart grid: a grand challenge for artificial
     intelligence", Communications of the ACM 55(4), 86-97 (April 2012).
    doi:10.1145/2133806.2133825

namely challenge #1 of Section 2 (Demand-Side Management):

    "Designing automation technologies for heterogeneous devices that learn to
     adapt their energy consumption against real-time price signals when faced
     with uncertainty in predictions of future demand and supply, the individual
     users' preferences, and the constraints of the overarching system
     (domestic, commercial, or industrial) within which it is deployed"

and the technical warning that accompanies it, which is the phenomenon this
benchmark measures:

    "even RTP can create unexpected peaks in demand, when all individuals respond
     to a signal in the same way, and inadvertently synchronize with others"
    (Section 2, Demand-Side Management)

The benchmark is a self-contained, dependency-light (numpy only) simulator of a
radial low-voltage distribution network with a heterogeneous population of
prosumers that own (a) inflexible load, (b) PV generation, and (c) shiftable
flexible blocks (home appliances and EV charging sessions).  A published price
signal (TOU or RTP) is broadcast.  Controllers decide *when* each flexible block
runs.  Network capacity limits couple the agents: a controller that concentrates
flexible demand in the cheapest hour creates a new peak, overloads the feeder
transformer and is penalised.

Everything is deterministic given a scenario seed.

Controllers
-----------
  unmanaged            no demand-side management (reference floor)
  tou_greedy           PUBLIC BASELINE.  Every agent moves its flexible block to
                       the cheapest slot it can reach (ties -> earliest).  This
                       is the "tariff-following" behaviour the paper describes as
                       current practice, and it is the classic demonstration of
                       price-response herding.
  greedy_coordinated   hand-engineered smart baseline: a repair heuristic that
                       uses the *published* day-ahead load forecast to keep
                       every node inside its capacity while chasing cheap slots.
  learned_local        LEARNED.  A softmax policy over start slots, per flexible
                       block, whose features use only information available to a
                       single prosumer: its own forecasts, its own window, and
                       the broadcast price path.  Trained by REINFORCE directly
                       on the system cost (no teacher, no imitation).
  learned_coordinated  the same learner, but the DSO additionally broadcasts its
                       published day-ahead aggregate load forecast (root level
                       and the agent's own node level, normalised by the
                       respective unmanaged peak so that the broadcast does not
                       depend on the coupling lambda).  Three extra features;
                       otherwise identical.
  clairvoyant_greedy   reference: the same repair heuristic, but run on the
                       *realised* loads.  It is a hand-engineered clairvoyant
                       reference, NOT an upper bound on the achievable cost.

Metrics
-------
  cost                 total system cost = energy + capacity-overload + demand
  peak_kw              peak aggregate demand at the root transformer
  paf                  peak amplification factor = peak(DR) / peak(unmanaged)
  overload_kwh         energy served above every network capacity limit
  elasticity           sup over price perturbations of ||d profile|| / ||d price||

Run
---
    python sgai_ddr.py experiments --out results.json
    python sgai_ddr.py selfcheck
"""
from __future__ import annotations

import argparse
import dataclasses
import json
import math
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

# --------------------------------------------------------------------------
# Configuration
# --------------------------------------------------------------------------

T = 96                      # 30-minute slots over a 2-day horizon (48 h)
DT_H = 0.5                  # slot length in hours
N_AGENTS = 60
N_SUB = 3                   # substations under the root transformer
N_FEED = 6                  # feeders under the substations
PRICE_SCALE = 0.45          # currency units used to normalise price features
LOAD_SCALE = 20.0           # kW used to normalise load features
OVERLOAD_MULT = 10.0        # overload penalty = OVERLOAD_MULT * max(price)
DEMAND_CHARGE = 0.10        # currency per kW of root peak (demand charge)
CAP_LAMBDAS = (0.60, 0.70, 0.80, 0.90, 1.00, 1.15, 1.35, 1.60)

# feature layout ------------------------------------------------------------
F_LOCAL_NAMES = [
    "bias",
    "price",
    "price_minus_window_start",
    "price_minus_window_min",
    "price_minus_window_mean",
    "price_minus_window_max",
    "position_in_window",
    "soft_rank_in_window",
    "soft_cheapest_in_window",
    "is_window_earliest",
    "is_window_latest",
    "own_forecast_net_load",
    "own_forecast_pv",
    "own_forecast_block_load",
    "cos_time",
    "sin_time",
    "block_energy",
    "agent_flexible_energy",
    "agent_base_load_scale",
    "is_ev",
    "n_blocks_of_agent",
    "price_dev_x_soft_rank_centre",
    "soft_cheapest_x_soft_rank_centre",
]
F_COORD_NAMES = [
    "broadcast_root_load_ratio",
    "broadcast_node_load_ratio",
    "broadcast_window_flexible_share",
]
F_NAMES = F_LOCAL_NAMES + F_COORD_NAMES

LOGIT_CLIP = 12.0
SOFT_TAU = 0.05             # temperature (currency units) of the smooth price-rank surrogates


# --------------------------------------------------------------------------
# Scenario
# --------------------------------------------------------------------------

@dataclasses.dataclass
class Scenario:
    """A single frozen instance of the benchmark world."""

    seed: int
    price: np.ndarray                 # (T,)
    price_family: str
    base_fc: np.ndarray               # (N, T) forecast inflexible load, kW
    base_actual: np.ndarray           # (N, T) realised inflexible load, kW
    pv_fc: np.ndarray                 # (N, T) forecast PV, kW
    pv_actual: np.ndarray             # (N, T) realised PV, kW
    agent_node: np.ndarray            # (N,) feeder node index
    is_ev: np.ndarray                 # (N,) bool
    agent_scale: np.ndarray           # (N,)
    block_agent: np.ndarray           # (B,)
    block_energy: np.ndarray          # (B,) kWh
    block_power: np.ndarray           # (B,) kW
    block_slots: np.ndarray           # (B,) consecutive slots per block
    block_start_lo: np.ndarray        # (B,) earliest feasible start
    block_start_hi: np.ndarray        # (B,) latest feasible start
    node_parent: np.ndarray           # (n_nodes,) parent node (-1 for root)
    node_level: np.ndarray            # (n_nodes,) 0 root, 1 sub, 2 feeder
    node_capacity: np.ndarray        # (n_nodes,) set by the coupling lambda
    incidence: np.ndarray             # (n_nodes, N) 0/1 ancestor matrix
    ancestors: List[List[int]] = dataclasses.field(default_factory=list)
    root: int = 0

    @property
    def n_agents(self) -> int:
        return self.base_fc.shape[0]

    @property
    def n_blocks(self) -> int:
        return int(self.block_agent.shape[0])

    @property
    def n_nodes(self) -> int:
        return int(self.node_parent.shape[0])

    def block_candidates(self, b: int) -> np.ndarray:
        lo = int(self.block_start_lo[b])
        hi = min(int(self.block_start_hi[b]), T - int(self.block_slots[b]))
        if hi < lo:
            hi = lo
        return np.arange(lo, hi + 1, dtype=np.int64)


def _diurnal_shape(T_: int) -> np.ndarray:
    h = np.arange(T_) * DT_H
    shape = (0.35
             + 0.45 * np.exp(-0.5 * ((h - 19.0) / 2.2) ** 2)
             + 0.25 * np.exp(-0.5 * ((h - 8.0) / 1.8) ** 2)
             + 0.18 * np.exp(-0.5 * ((h - 13.0) / 2.5) ** 2))
    return shape / shape.max()


def _pv_shape(T_: int) -> np.ndarray:
    h = np.arange(T_) * DT_H
    s = np.exp(-0.5 * ((h - 13.0) / 3.4) ** 2)
    s = np.where((h < 6.5) | (h > 20.5), 0.0, s)
    return s / s.max()


def _make_price(rng: np.random.Generator, family: str) -> Tuple[np.ndarray, str]:
    hours = np.arange(T) * DT_H
    hour = hours % 24.0
    night = (hour >= 23.0) | (hour < 7.0)
    peak = (hour >= 17.0) & (hour < 21.0)
    mid = ~night & ~peak
    if family == "tou":
        p_night = float(rng.uniform(0.07, 0.13))
        p_mid = float(rng.uniform(0.16, 0.26))
        p_peak = float(rng.uniform(0.38, 0.62))
        price = np.where(night, p_night, np.where(peak, p_peak, p_mid))
        price = price + rng.normal(0.0, 0.004, size=T)      # metering noise
        return np.maximum(price, 0.02), "tou"
    if family == "rtp":
        base = np.where(night, 0.10, np.where(peak, 0.45, 0.21))
        walk = np.cumsum(rng.normal(0.0, 0.012, size=T))
        walk -= walk.mean()
        price = base * (1.0 + 0.25 * walk / (np.abs(walk).max() + 1e-9))
        spikes = rng.random(T) < 0.03
        price[spikes] *= float(rng.uniform(1.5, 3.0))
        price = price + rng.normal(0.0, 0.006, size=T)
        return np.maximum(price, 0.02), "rtp"
    raise ValueError(f"unknown price family {family!r}")


def generate_scenario(seed: int, family: str = "tou") -> Scenario:
    """Build one deterministic scenario from its seed."""
    rng = np.random.default_rng(seed)
    price, family = _make_price(rng, family)

    # ---- network --------------------------------------------------------
    node_parent: List[int] = [-1]
    node_level: List[int] = [0]
    feeders: List[int] = []
    for _ in range(N_SUB):
        node_parent.append(0)
        node_level.append(1)
        sub = len(node_parent) - 1
        for _ in range(N_FEED // N_SUB):
            node_parent.append(sub)
            node_level.append(2)
            feeders.append(len(node_parent) - 1)
    node_parent_arr = np.array(node_parent, dtype=np.int64)
    node_level_arr = np.array(node_level, dtype=np.int64)

    n_nodes = len(node_parent)
    ancestors: List[List[int]] = []
    for node in range(n_nodes):
        chain: List[int] = []
        cur = node
        while cur != -1:
            chain.append(cur)
            cur = int(node_parent_arr[cur])
        ancestors.append(chain)

    n = N_AGENTS
    agent_node = np.array(feeders, dtype=np.int64)[rng.integers(0, len(feeders), size=n)]
    incidence = np.zeros((n_nodes, n), dtype=np.float64)
    for node in range(n_nodes):
        for j in ancestors[node]:
            incidence[j] += 1.0

    # ---- population -----------------------------------------------------
    is_ev = rng.random(n) < 0.30
    agent_scale = np.clip(rng.gamma(shape=2.2, scale=0.55, size=n), 0.35, 2.6)

    load_shape = _diurnal_shape(T)
    pv_shape = _pv_shape(T)

    base_fc = np.empty((n, T))
    for i in range(n):
        amp = agent_scale[i] * rng.uniform(0.9, 1.4)
        base_fc[i] = amp * load_shape * (1.0 + rng.normal(0.0, 0.06, size=T))
    base_fc = np.maximum(base_fc, 0.05)

    eps = rng.normal(0.0, 1.0, size=(n, T))
    smooth = np.zeros_like(eps)
    acc = np.zeros(n)
    for t in range(T):
        acc = 0.55 * acc + 0.45 * eps[:, t]
        smooth[:, t] = acc
    sd = smooth.std(axis=1, keepdims=True) + 1e-9
    base_actual = base_fc * (1.0 + 0.05 * smooth / sd)

    has_pv = rng.random(n) < 0.45
    pv_fc = np.zeros((n, T))
    for i in range(n):
        if has_pv[i]:
            amp = agent_scale[i] * rng.uniform(0.8, 2.2)
            cloud = np.clip(1.0 + rng.normal(0.0, 0.18, size=T), 0.15, 1.6)
            pv_fc[i] = amp * pv_shape * cloud
    pv_actual = np.maximum(pv_fc * (1.0 + rng.normal(0.0, 0.22, size=(n, T))), 0.0)

    # ---- flexible blocks ------------------------------------------------
    b_agent: List[int] = []
    b_energy: List[float] = []
    b_power: List[float] = []
    b_slots: List[int] = []
    b_lo: List[int] = []
    b_hi: List[int] = []
    for i in range(n):
        if is_ev[i]:
            e = float(rng.uniform(12.0, 30.0))
            p = float(rng.choice([7.2, 11.0]))
            k = max(1, int(round(e / (p * DT_H))))
            lo = 36 + int(rng.integers(0, 11))           # arrival 18:00-23:00, day 1
            hi = 62 + int(rng.integers(0, 15))           # deadline 07:00-14:30, day 2
            b_agent.append(i); b_energy.append(e); b_power.append(p)
            b_slots.append(k); b_lo.append(lo); b_hi.append(hi)
        else:
            for _ in range(int(rng.integers(1, 4))):
                e = float(rng.uniform(0.8, 3.2))
                lo = min(30 + int(rng.integers(0, 15)), 44)
                hi = min(lo + int(rng.integers(4, 18)), T - 1)
                b_agent.append(i); b_energy.append(e); b_power.append(e / DT_H)
                b_slots.append(1); b_lo.append(lo); b_hi.append(hi)

    scn = Scenario(
        seed=seed, price=price, price_family=family,
        base_fc=base_fc, base_actual=base_actual, pv_fc=pv_fc, pv_actual=pv_actual,
        agent_node=agent_node, is_ev=is_ev, agent_scale=agent_scale,
        block_agent=np.array(b_agent, dtype=np.int64),
        block_energy=np.array(b_energy),
        block_power=np.array(b_power),
        block_slots=np.array(b_slots, dtype=np.int64),
        block_start_lo=np.array(b_lo, dtype=np.int64),
        block_start_hi=np.array(b_hi, dtype=np.int64),
        node_parent=node_parent_arr, node_level=node_level_arr,
        node_capacity=np.zeros(n_nodes), incidence=incidence, ancestors=ancestors,
    )
    set_capacities(scn, 1.0)
    return scn


def set_capacities(scn: Scenario, lam: float) -> None:
    """Every network capacity becomes `lam` times that node's unmanaged peak.

    lam < 1 means the network is tight (the unmanaged peak overloads it), lam > 1
    means there is headroom.  This single knob is the *coupling strength*.
    """
    prof = aggregate_profile(scn, plan_unmanaged(scn), realised=True)
    scn.node_capacity = np.maximum(lam * prof.max(axis=1), 1e-6)


# --------------------------------------------------------------------------
# Plans and profiles
# --------------------------------------------------------------------------

def plan_unmanaged(scn: Scenario) -> np.ndarray:
    return scn.block_start_lo.copy()


def plan_tou_greedy(scn: Scenario) -> np.ndarray:
    """PUBLIC BASELINE: every block moves to the cheapest slot it can reach.

    Ties break towards the earliest slot, i.e. the customer starts as soon as
    the cheap period opens - exactly the herding behaviour the paper warns of.
    """
    starts = np.empty(scn.n_blocks, dtype=np.int64)
    for b in range(scn.n_blocks):
        cands = scn.block_candidates(b)
        starts[b] = cands[int(np.argmin(scn.price[cands]))]
    return starts


def plan_uniform_random(scn: Scenario, rng: np.random.Generator) -> np.ndarray:
    """CONTROL: every block starts uniformly at random inside its own window.

    This isolates the contribution of *learning* from the contribution of mere
    randomisation: random spreading already breaks the herding, so if the
    learned controller does not beat this control, learning adds nothing.
    """
    starts = np.empty(scn.n_blocks, dtype=np.int64)
    for b in range(scn.n_blocks):
        cands = scn.block_candidates(b)
        starts[b] = cands[int(rng.integers(0, len(cands)))]
    return starts


def _block_profile(scn: Scenario, starts: np.ndarray) -> np.ndarray:
    prof = np.zeros((scn.n_blocks, T))
    for b in range(scn.n_blocks):
        s = int(starts[b])
        k = int(scn.block_slots[b])
        prof[b, s:s + k] = scn.block_power[b]
    return prof


def agent_net_load(scn: Scenario, starts: np.ndarray, realised: bool = True) -> np.ndarray:
    """(N, T) net import per agent in kW (surplus generation is curtailed)."""
    base = scn.base_actual if realised else scn.base_fc
    pv = scn.pv_actual if realised else scn.pv_fc
    gen = np.zeros((scn.n_agents, T))
    np.add.at(gen, scn.block_agent, _block_profile(scn, starts))
    return np.maximum(base + gen - pv, 0.0)


def aggregate_profile(scn: Scenario, starts: np.ndarray, realised: bool = True) -> np.ndarray:
    """(n_nodes, T) aggregate net demand per network node, kW."""
    return scn.incidence @ agent_net_load(scn, starts, realised=realised)


def evaluate_plan(scn: Scenario, starts: np.ndarray) -> Dict[str, float]:
    """Cost and physical metrics of a plan."""
    net = agent_net_load(scn, starts, realised=True)
    agg = scn.incidence @ net
    energy_cost = float((scn.price[None, :] * net).sum() * DT_H)
    overflow = np.maximum(agg - scn.node_capacity[:, None], 0.0)
    overload_kwh = float(overflow.sum() * DT_H)
    overload_cost = overload_kwh * OVERLOAD_MULT * float(scn.price.max())
    root = agg[scn.root]
    peak = float(root.max())
    demand_cost = DEMAND_CHARGE * peak
    return {
        "cost": energy_cost + overload_cost + demand_cost,
        "energy_cost": energy_cost,
        "overload_cost": overload_cost,
        "demand_cost": demand_cost,
        "overload_kwh": overload_kwh,
        "peak_kw": peak,
        "root_import_kwh": float(root.sum() * DT_H),
    }


def unmanaged_peak(scn: Scenario) -> float:
    return float(aggregate_profile(scn, plan_unmanaged(scn), realised=True)[scn.root].max())


# --------------------------------------------------------------------------
# Greedy coordinated baseline / clairvoyant reference
# --------------------------------------------------------------------------

def greedy_coordinated(scn: Scenario, clairvoyant: bool = False,
                       max_passes: int = 40) -> np.ndarray:
    """Repair heuristic: keep every node inside its capacity while chasing cheap slots.

    clairvoyant=False uses the published forecasts (the day-ahead load forecast
    and the broadcast price path): the "hand-engineered smart" baseline.
    clairvoyant=True uses the realised loads: the reference ceiling.
    """
    realised = bool(clairvoyant)
    starts = plan_unmanaged(scn).copy()
    agg = aggregate_profile(scn, starts, realised=realised)
    base = scn.base_actual if realised else scn.base_fc
    pv = scn.pv_actual if realised else scn.pv_fc

    for _ in range(max_passes):
        overflow = agg - scn.node_capacity[:, None]
        node, slot = np.unravel_index(int(np.argmax(overflow)), overflow.shape)
        if overflow[node, slot] <= 1e-9:
            break
        agents_under = np.nonzero(scn.incidence[node] > 0)[0]
        best: Optional[Tuple[float, int, int]] = None
        for b in range(scn.n_blocks):
            if scn.block_agent[b] not in agents_under:
                continue
            s = int(starts[b])
            if not (s <= slot < s + int(scn.block_slots[b])):
                continue
            k = int(scn.block_slots[b])
            p = float(scn.block_power[b])
            chain = scn.ancestors[int(scn.agent_node[int(scn.block_agent[b])])]
            for a in scn.block_candidates(b):
                a = int(a)
                if a == s:
                    continue
                feasible = True
                for j in chain:
                    for t in range(a, a + k):
                        if agg[j, t] + p > scn.node_capacity[j] + 1e-9:
                            feasible = False
                            break
                    if not feasible:
                        break
                if not feasible:
                    continue
                score = float(scn.price[a]) - float(scn.price[s])
                if best is None or score < best[0]:
                    best = (score, b, a)
        if best is None:
            break
        _, b, a = best
        s = int(starts[b])
        k = int(scn.block_slots[b])
        p = float(scn.block_power[b])
        chain = scn.ancestors[int(scn.agent_node[int(scn.block_agent[b])])]
        for j in chain:
            agg[j, s:s + k] -= p
            agg[j, a:a + k] += p
        starts[b] = a
    return starts


# --------------------------------------------------------------------------
# Features
# --------------------------------------------------------------------------

class FeatureCache:
    """Per-scenario features for every (block, candidate start slot)."""

    def __init__(self, scn: Scenario, coordinated: bool):
        self.scn = scn
        self.coordinated = coordinated
        self._peak: Optional[np.ndarray] = None
        self.candidates: List[np.ndarray] = []
        feats: List[np.ndarray] = []
        offsets: List[int] = []
        for b in range(scn.n_blocks):
            cands = scn.block_candidates(b)
            f = self._block_features(scn, b, cands)
            offsets.append((offsets[-1] if offsets else 0) + len(cands))
            self.candidates.append(cands)
            feats.append(f)
        self.offsets = np.array(offsets, dtype=np.int64)
        self.features = np.concatenate(feats, axis=0) if feats else np.zeros((0, 1))
        self.rows_of_block = [
            np.arange(0 if b == 0 else int(self.offsets[b - 1]), int(self.offsets[b]), dtype=np.int64)
            for b in range(scn.n_blocks)
        ]
        self.n_rows = int(self.offsets[-1]) if len(self.offsets) else 0

    def _block_features(self, scn: Scenario, b: int, cands: np.ndarray) -> np.ndarray:
        """Features of every candidate start slot.

        Every price-dependent feature is a *continuous* function of the price
        vector: the price itself, the price relative to the window minimum /
        mean / maximum (all continuous), and two smooth surrogates for "how
        cheap is this slot" (a soft-min weight and a soft rank).  No feature
        uses an argmin/argsort of the price, because those are discontinuous
        and would make the controller's response to price discontinuous too.
        """
        i = int(scn.block_agent[b])
        lo = int(cands[0])
        hi = int(cands[-1])
        win = scn.price[lo:hi + 1]
        p = scn.price[cands]
        p_min, p_mean, p_max = float(win.min()), float(win.mean()), float(win.max())
        pos = (cands - lo) / max(hi - lo, 1)
        # soft rank: fraction of the window that is (softly) cheaper than this slot
        diff = (p[:, None] - win[None, :]) / SOFT_TAU
        soft_rank = (1.0 / (1.0 + np.exp(-np.clip(diff, -60.0, 60.0)))).mean(axis=1)
        soft_cheapest = np.exp(-np.clip((p - p_min) / SOFT_TAU, -60.0, 60.0))
        is_earliest = (cands == lo).astype(np.float64)
        is_latest = (cands == hi).astype(np.float64)
        own_net = scn.base_fc[i, cands] + scn.block_power[b] - scn.pv_fc[i, cands]
        own_pv = scn.pv_fc[i, cands]
        hours = cands * DT_H
        ang = 2.0 * math.pi * hours / 24.0
        n_agent_blocks = int((scn.block_agent == i).sum())
        cols = [
            np.ones(len(cands)),
            p / PRICE_SCALE,
            (p - scn.price[lo]) / PRICE_SCALE,
            (p - p_min) / PRICE_SCALE,
            (p - p_mean) / PRICE_SCALE,
            (p - p_max) / PRICE_SCALE,
            pos,
            soft_rank,
            soft_cheapest,
            is_earliest,
            is_latest,
            own_net / LOAD_SCALE,
            own_pv / LOAD_SCALE,
            np.full(len(cands), scn.block_power[b] / LOAD_SCALE),
            np.cos(ang),
            np.sin(ang),
            np.full(len(cands), scn.block_energy[b] / 20.0),
            np.full(len(cands), float(scn.block_energy[scn.block_agent == i].sum()) / 20.0),
            np.full(len(cands), float(scn.base_fc[i].mean()) / LOAD_SCALE),
            np.full(len(cands), 1.0 if scn.is_ev[i] else 0.0),
            np.full(len(cands), n_agent_blocks / 4.0),
            (p - p_mean) / PRICE_SCALE * (soft_rank - 0.5),
            soft_cheapest * (soft_rank - 0.5),
        ]
        if self.coordinated:
            # Broadcast grid state: the operator's published day-ahead load
            # forecast, normalised by each node's unmanaged peak so that the
            # features do not depend on the coupling lambda (the controller is
            # trained across the whole operating regime).
            net_fc = _forecast_agent_net(scn)
            agg_fc = scn.incidence @ net_fc
            node = int(scn.agent_node[i])
            peak = self.unmanaged_peak()
            root_ratio = agg_fc[scn.root, cands] / peak[scn.root]
            node_ratio = agg_fc[node, cands] / peak[node]
            share = np.full(len(cands), _flexible_energy_in_window(scn, lo, hi) / 60.0)
            cols += [root_ratio, node_ratio, share]
        return np.stack(cols, axis=1)

    def unmanaged_peak(self) -> np.ndarray:
        """(n_nodes,) peak unmanaged demand per node (lambda-invariant)."""
        if getattr(self, "_peak", None) is None:
            prof = aggregate_profile(self.scn, plan_unmanaged(self.scn), realised=True)
            self._peak = np.maximum(prof.max(axis=1), 1e-6)
        return self._peak


def _forecast_agent_net(scn: Scenario) -> np.ndarray:
    starts = plan_unmanaged(scn)
    gen = np.zeros((scn.n_agents, T))
    np.add.at(gen, scn.block_agent, _block_profile(scn, starts))
    return np.maximum(scn.base_fc + gen - scn.pv_fc, 0.0)


def _flexible_energy_in_window(scn: Scenario, lo: int, hi: int) -> float:
    m = (scn.block_start_lo >= lo) & (scn.block_start_lo <= hi)
    return float(scn.block_energy[m].sum())


# --------------------------------------------------------------------------
# Learned policy
# --------------------------------------------------------------------------

class SoftmaxPolicy:
    """Shared-parameter softmax policy over the start slot of each flexible block."""

    def __init__(self, n_features: int, seed: int = 0):
        self.w = np.zeros(n_features)
        self.rng = np.random.default_rng(seed)
        self._cache: Optional[FeatureCache] = None
        self._probs: Optional[np.ndarray] = None

    def probs(self, cache: FeatureCache) -> np.ndarray:
        """(n_blocks, max_candidates) padded probability matrix + row offsets."""
        if self._cache is cache and self._probs is not None:
            return self._probs
        f = cache.features
        s = np.clip(f @ self.w, -LOGIT_CLIP, LOGIT_CLIP)
        starts = cache.rows_of_block
        probs = np.zeros(len(starts), dtype=object)
        out = np.zeros((cache.scn.n_blocks, max(len(c) for c in cache.candidates)),
                       dtype=np.float64)
        for b, rows in enumerate(starts):
            sb = s[rows]
            e = np.exp(sb - sb.max())
            pb = e / e.sum()
            out[b, :len(pb)] = pb
        self._cache = cache
        self._probs = out
        return out

    def sample(self, cache: FeatureCache) -> np.ndarray:
        P = self.probs(cache)
        u = self.rng.random(cache.scn.n_blocks)
        starts = np.empty(cache.scn.n_blocks, dtype=np.int64)
        for b in range(cache.scn.n_blocks):
            c = np.cumsum(P[b])
            j = int(np.searchsorted(c, u[b], side="right"))
            j = min(j, len(cache.candidates[b]) - 1)
            starts[b] = cache.candidates[b][j]
        return starts

    def expected_profile(self, cache: FeatureCache) -> np.ndarray:
        """Expected (N, T) import profile of the stochastic policy."""
        scn = cache.scn
        P = self.probs(cache)
        exp_gen = np.zeros((scn.n_agents, T))
        for b in range(scn.n_blocks):
            cands = cache.candidates[b]
            k = int(scn.block_slots[b])
            for j, s in enumerate(cands):
                p = P[b, j]
                if p < 1e-12:
                    continue
                exp_gen[int(scn.block_agent[b]), int(s):int(s) + k] += p * scn.block_power[b]
        return np.maximum(scn.base_actual + exp_gen - scn.pv_actual, 0.0)

    def logprob_grad(self, cache: FeatureCache, starts: np.ndarray) -> np.ndarray:
        """Gradient of the joint log-probability of the action w.r.t. self.w."""
        f = cache.features
        P = self.probs(cache)
        g = np.zeros_like(self.w)
        for b, rows in enumerate(cache.rows_of_block):
            fb = f[rows]
            pb = P[b, :len(rows)]
            j = int(np.searchsorted(cache.candidates[b], starts[b]))
            g += fb[j] - pb @ fb
        return g


# --------------------------------------------------------------------------
# REINFORCE training
# --------------------------------------------------------------------------

def _policy_mean_cost(pol: SoftmaxPolicy, caches: List[FeatureCache],
                       n_rep: int = 1) -> float:
    """Mean system cost of the current policy over a set of scenarios."""
    costs = []
    for cache in caches:
        set_capacities(cache.scn, 1.0)
        c = 0.0
        for _ in range(n_rep):
            c += evaluate_plan(cache.scn, pol.sample(cache))["cost"]
        costs.append(c / n_rep)
    return float(np.mean(costs))


def train_policy(caches: List[FeatureCache], iterations: int = 3000, batch: int = 8,
                 lr: float = 0.01, seed: int = 0, val_every: int = 100,
                 verbose: bool = True) -> SoftmaxPolicy:
    """REINFORCE with a leave-one-out batch baseline and best-checkpoint selection.

    The reward is the *system* cost, so the shared policy sees the capacity
    externality that couples the agents.  Only local information is used.
    The coupling strength lambda is re-drawn for every training scenario, so the
    controller is trained across the whole operating regime rather than at one
    operating point.
    """
    n_feat = int(caches[0].features.shape[1])
    pol = SoftmaxPolicy(n_feat, seed=seed)
    m = np.zeros_like(pol.w)
    v = np.zeros_like(pol.w)
    b1, b2, eps = 0.9, 0.999, 1e-8
    best_w = pol.w.copy()
    best_val = float("inf")
    val = caches[:min(24, len(caches))]
    rng = np.random.default_rng(seed + 991)

    for it in range(iterations):
        costs = np.empty(batch)
        grads = []
        for k in range(batch):
            cache = caches[int(rng.integers(0, len(caches)))]
            # train across the whole operating regime: the coupling strength is
            # re-drawn for every training scenario so that the controller does
            # not specialise to one network tightness.
            lam = float(CAP_LAMBDAS[int(rng.integers(0, len(CAP_LAMBDAS)))])
            set_capacities(cache.scn, lam)
            starts = pol.sample(cache)
            costs[k] = evaluate_plan(cache.scn, starts)["cost"]
            grads.append(pol.logprob_grad(cache, starts))
        total = float(costs.sum())
        loo = (total - costs) / max(batch - 1, 1)
        scale = float(costs.std()) + 1e-6
        adv = (loo - costs) / scale
        g = np.zeros_like(pol.w)
        for k in range(batch):
            g += adv[k] * grads[k]
        g /= (batch * max(caches[0].scn.n_blocks, 1))
        m = b1 * m + (1 - b1) * g
        v = b2 * v + (1 - b2) * g * g
        mh = m / (1 - b1 ** (it + 1))
        vh = v / (1 - b2 ** (it + 1))
        pol.w += lr * mh / (np.sqrt(vh) + eps)
        if val_every and (it % val_every == 0 or it == iterations - 1):
            val_cost = _policy_mean_cost(pol, val, n_rep=3)
            if val_cost < best_val:
                best_val = val_cost
                best_w = pol.w.copy()
            if verbose:
                print(f"    iter {it:5d}  train {costs.mean():10.2f}  val {val_cost:10.2f}  "
                      f"best {best_val:10.2f}  |w| {np.linalg.norm(pol.w):.3f}")
    if best_val < float("inf"):
        pol.w = best_w.copy()
    return pol


# --------------------------------------------------------------------------
# Elasticity
# --------------------------------------------------------------------------

def tie_pair(scn: Scenario) -> Optional[Tuple[int, int]]:
    """Two slots that can be made price-equivalent so that the naive rule flips.

    We pick, among all flexible blocks, the pair (a, b) (a < b) that minimises
    the price gap between the two cheapest slots of that block's window, because
    that is where the tariff-following rule is closest to a discontinuity.
    """
    best: Optional[Tuple[float, int, int]] = None
    for b in range(scn.n_blocks):
        cands = scn.block_candidates(b)
        p = scn.price[cands]
        order = np.argsort(p, kind="stable")
        if len(order) < 2:
            continue
        i, j = int(cands[order[0]]), int(cands[order[1]])
        gap = float(p[order[1]] - p[order[0]])
        lo, hi = (i, j) if i < j else (j, i)
        if best is None or gap < best[0]:
            best = (gap, lo, hi)
    if best is None:
        return None
    return int(best[1]), int(best[2])


def _elasticity_probe(scn: Scenario, epsilons: Sequence[float],
                      coordinated: bool, pol: Optional[SoftmaxPolicy]) -> Dict[str, float]:
    """Price elasticity at a constructed price tie.

    The two slots returned by `tie_pair` are made price-equivalent; the price of
    the earlier one is then raised by eps.  For the tariff-following rule the
    whole population that was sitting on that slot moves to its runner-up, so
    the aggregate profile jumps by an amount that does *not* depend on eps and
    the elasticity jump/eps diverges.  For the learned (softmax) policy the
    expected profile moves continuously, so the elasticity stays bounded.
    """
    pair = tie_pair(scn)
    if pair is None:
        return {}
    a, b = pair
    p0 = scn.price.copy()
    p_tie = p0.copy()
    p_tie[b] = p0[a]                      # create the tie
    scn.price = p_tie
    base = aggregate_profile(scn, plan_tou_greedy(scn), realised=True)
    out: Dict[str, float] = {}
    if pol is not None:
        pol._cache = None
        pol._probs = None
        base_expected = pol.expected_profile(FeatureCache(scn, coordinated))
    for eps in epsilons:
        p = p_tie.copy()
        p[a] = p_tie[a] + eps
        scn.price = p
        if pol is None:
            prof = aggregate_profile(scn, plan_tou_greedy(scn), realised=True)
            jump = float(np.abs(prof - base).max())
        else:
            pol._cache = None
            pol._probs = None
            exp_prof = pol.expected_profile(FeatureCache(scn, coordinated))
            jump = float(np.abs(exp_prof - base_expected).max())
        out[f"{eps:.0e}"] = jump / eps
    scn.price = p0
    return out


# --------------------------------------------------------------------------
# Experiment driver
# --------------------------------------------------------------------------

def _summarise(rows: List[Dict[str, float]]) -> Dict[str, float]:
    out: Dict[str, float] = {}
    for f in ("cost", "energy_cost", "overload_cost", "overload_kwh", "peak_kw", "paf"):
        v = np.array([r[f] for r in rows], dtype=np.float64)
        sem = float(v.std(ddof=1) / math.sqrt(len(v))) if len(v) > 1 else 0.0
        out[f + "_mean"] = float(v.mean())
        out[f + "_sem"] = sem
        out[f + "_ci95"] = 1.96 * sem
    return out


CONTROLLERS = ("unmanaged", "tou_greedy", "uniform_random", "greedy_coordinated",
               "learned_local", "learned_coordinated", "clairvoyant_greedy")


def run_experiments(out_path: str, n_train: int = 900, n_test: int = 120,
                    iterations: int = 3000, batch: int = 8,
                    families: Sequence[str] = ("tou", "rtp"),
                    policy_reps: int = 8) -> Dict[str, Any]:
    t0 = time.time()
    print(f"building {n_train} training scenarios ...")
    train_cache = [FeatureCache(generate_scenario(1000 + s, families[s % len(families)]),
                                 coordinated=False) for s in range(n_train)]
    print("training learned_local ...")
    pol_local = train_policy(train_cache, iterations=iterations, batch=batch, seed=11)
    print("training learned_coordinated ...")
    train_cache_c = [FeatureCache(c.scn, coordinated=True) for c in train_cache]
    pol_coord = train_policy(train_cache_c, iterations=iterations, batch=batch, seed=12)

    test_scn = [generate_scenario(500000 + s, families[s % len(families)]) for s in range(n_test)]

    results: Dict[str, Any] = {
        "benchmark": "SGAI-DDR",
        "config": {
            "T": T, "dt_h": DT_H, "n_agents": N_AGENTS, "n_sub": N_SUB, "n_feed": N_FEED,
            "n_train": n_train, "n_test": n_test, "train_iterations": iterations,
            "train_batch": batch, "lambdas": list(CAP_LAMBDAS), "families": list(families),
            "overload_price_multiplier": OVERLOAD_MULT, "demand_charge_per_kw": DEMAND_CHARGE,
            "policy_repetitions": policy_reps,
            "feature_names": F_LOCAL_NAMES + F_COORD_NAMES,
            "train_seed_range": [1000, 1000 + n_train - 1],
            "test_seed_range": [500000, 500000 + n_test - 1],
        },
        "controllers": {},
        "by_lambda": {},
    }

    for name in CONTROLLERS:
        results["controllers"][name] = {}

    for lam in CAP_LAMBDAS:
        key = f"{lam:.2f}"
        results["by_lambda"][key] = {name: [] for name in CONTROLLERS}
        for si, scn in enumerate(test_scn):
            set_capacities(scn, lam)
            cache_l = FeatureCache(scn, coordinated=False)
            cache_c = FeatureCache(scn, coordinated=True)
            base_peak = unmanaged_peak(scn)
            stochastic: Dict[str, List[Dict[str, float]]] = {"learned_local": [],
                                                             "learned_coordinated": []}
            for _ in range(policy_reps):
                stochastic["learned_local"].append(
                    evaluate_plan(scn, pol_local.sample(cache_l)))
                stochastic["learned_coordinated"].append(
                    evaluate_plan(scn, pol_coord.sample(cache_c)))
            urng_rows: List[Dict[str, float]] = []
            for r in range(policy_reps):
                urng_rows.append(evaluate_plan(
                    scn, plan_uniform_random(scn, np.random.default_rng(900000 + 1000 * r + si))))
            deterministic = {
                "unmanaged": plan_unmanaged(scn),
                "tou_greedy": plan_tou_greedy(scn),
                "greedy_coordinated": greedy_coordinated(scn, clairvoyant=False),
                "clairvoyant_greedy": greedy_coordinated(scn, clairvoyant=True),
            }
            for name, starts in deterministic.items():
                m = evaluate_plan(scn, starts)
                rec = {"cost": m["cost"], "energy_cost": m["energy_cost"],
                       "overload_cost": m["overload_cost"], "overload_kwh": m["overload_kwh"],
                       "peak_kw": m["peak_kw"],
                       "paf": m["peak_kw"] / base_peak if base_peak > 0 else float("nan"),
                       "family": scn.price_family}
                results["by_lambda"][key][name].append(rec)
            for name, rows in list(stochastic.items()) + [("uniform_random", urng_rows)]:
                agg = {f: float(np.mean([r[f] for r in rows]))
                       for f in ("cost", "energy_cost", "overload_cost", "overload_kwh", "peak_kw")}
                agg["paf"] = agg["peak_kw"] / base_peak if base_peak > 0 else float("nan")
                agg["family"] = scn.price_family
                results["by_lambda"][key][name].append(agg)

    results["summary"] = {
        name: {key: _summarise(rows) for key, rows in per_lam.items()}
        for name, per_lam in results["by_lambda"].items()
    }

    # ---- paired comparisons against the public baseline ------------------
    print("paired comparisons against the public baseline ...")
    paired: Dict[str, Any] = {}
    for name in ("learned_local", "learned_coordinated", "uniform_random",
                 "greedy_coordinated", "unmanaged", "clairvoyant_greedy"):
        per_lam: Dict[str, Any] = {}
        for lam in CAP_LAMBDAS:
            key = f"{lam:.2f}"
            base = results["by_lambda"][key]["tou_greedy"]
            other = results["by_lambda"][key][name]
            d = np.array([b["cost"] - o["cost"] for b, o in zip(base, other)])
            n = len(d)
            sem = float(d.std(ddof=1) / math.sqrt(n)) if n > 1 else 0.0
            ratio = np.array([b["cost"] / max(o["cost"], 1e-9) for b, o in zip(base, other)])
            paf_d = np.array([b["paf"] - o["paf"] for b, o in zip(base, other)])
            per_lam[key] = {
                "mean_cost_reduction_vs_tou_greedy": float(d.mean()),
                "ci95_of_reduction": 1.96 * sem,
                "mean_ratio_tou_greedy_over_method": float(ratio.mean()),
                "median_ratio": float(np.median(ratio)),
                "win_rate": float((d > 0).mean()),
                "mean_paf_reduction": float(paf_d.mean()),
                "ci95_paf_reduction": 1.96 * float(paf_d.std(ddof=1) / math.sqrt(n)) if n > 1 else 0.0,
            }
        paired[name] = per_lam
    results["paired_vs_tou_greedy"] = paired

    # ---- paired comparisons against the random-spreading control ---------
    def _paired_block(ref: str, target: str) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for lam in CAP_LAMBDAS:
            key = f"{lam:.2f}"
            a = results["by_lambda"][key][ref]
            b = results["by_lambda"][key][target]
            diff = np.array([x["cost"] - y["cost"] for x, y in zip(a, b)])
            n = len(diff)
            sem = float(diff.std(ddof=1) / math.sqrt(n)) if n > 1 else 0.0
            out[key] = {
                "mean_cost_difference": float(diff.mean()),
                "ci95": 1.96 * sem,
                "fraction_target_cheaper": float((diff < 0).mean()),
                "mean_energy_cost_ref": float(np.mean([x["energy_cost"] for x in a])),
                "mean_energy_cost_target": float(np.mean([y["energy_cost"] for y in b])),
            }
        return out

    results["paired_learned_vs_uniform_random"] = _paired_block("learned_local", "uniform_random")
    results["paired_learned_vs_greedy_coordinated"] = _paired_block(
        "learned_local", "greedy_coordinated")
    results["paired_coordinated_vs_local"] = _paired_block("learned_coordinated", "learned_local")
    results["learned_policy_weights"] = {
        "learned_local": [round(float(x), 6) for x in pol_local.w],
        "learned_coordinated": [round(float(x), 6) for x in pol_coord.w],
    }

    # ---- per price family -----------------------------------------------
    by_family: Dict[str, Any] = {}
    for fam in families:
        by_family[fam] = {}
        for name in CONTROLLERS:
            rows_by_lam: Dict[str, Any] = {}
            for lam in CAP_LAMBDAS:
                key = f"{lam:.2f}"
                rows = [r for r in results["by_lambda"][key][name] if r["family"] == fam]
                rows_by_lam[key] = _summarise(rows) if rows else {}
            by_family[fam][name] = rows_by_lam
    results["by_price_family"] = by_family

    print("measuring price elasticity ...")
    deltas = (1e-2, 1e-3, 1e-4, 1e-5, 1e-6)
    el_naive: Dict[float, List[float]] = {d: [] for d in deltas}
    el_learned: Dict[float, List[float]] = {d: [] for d in deltas}
    for scn in test_scn[:20]:
        set_capacities(scn, 1.0)
        r0 = _elasticity_probe(scn, deltas, False, None)
        r1 = _elasticity_probe(scn, deltas, False, pol_local)
        for d in deltas:
            el_naive[d].append(r0[f"{d:.0e}"])
            el_learned[d].append(r1[f"{d:.0e}"])
    results["elasticity"] = {
        "probe": ("two slots of the tariff are made price-equivalent (a tie); the price of "
                  "the earlier one is then raised by eps and the sup-norm change of the "
                  "aggregate profile is divided by eps"),
        "naive_tou_greedy": {f"{d:.0e}": float(np.mean(v)) for d, v in el_naive.items()},
        "learned_local": {f"{d:.0e}": float(np.mean(v)) for d, v in el_learned.items()},
        "note": ("the tariff-following rule jumps by a fixed amount for any eps > 0, so its "
                 "price elasticity diverges like 1/eps; the learned softmax policy has a "
                 "bounded price elasticity"),
    }

    results["runtime_seconds"] = round(time.time() - t0, 1)
    results["environment"] = {
        "python": __import__("platform").python_version(),
        "numpy": np.__version__,
        "note": "the whole benchmark is deterministic given the scenario seeds; only the "
                "stochastic controllers draw from seeded generators",
    }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)
    print(f"wrote {out_path} ({results['runtime_seconds']} s)")
    return results


def selfcheck() -> None:
    """Determinism and sanity checks."""
    a = generate_scenario(12345, "tou")
    b = generate_scenario(12345, "tou")
    assert np.array_equal(a.price, b.price)
    assert np.array_equal(a.base_actual, b.base_actual)
    assert np.array_equal(a.pv_actual, b.pv_actual)
    s1, s2 = plan_tou_greedy(a), plan_tou_greedy(b)
    assert np.array_equal(s1, s2)
    assert abs(evaluate_plan(a, s1)["cost"] - evaluate_plan(b, s2)["cost"]) < 1e-9

    peaks = []
    for s in range(200):
        scn = generate_scenario(700000 + s, "tou")
        set_capacities(scn, 1.0)
        base = unmanaged_peak(scn)
        pk = evaluate_plan(scn, plan_tou_greedy(scn))["peak_kw"]
        peaks.append(pk / base)
    p = np.array(peaks)
    print(f"PAF(tou_greedy): mean {p.mean():.3f} median {np.median(p):.3f} "
          f"max {p.max():.3f} frac>1 {(p > 1).mean():.3f}")
    assert p.mean() > 1.0, "expected the naive tariff-following rule to amplify the peak"

    scn = generate_scenario(700001, "tou")
    set_capacities(scn, 1.0)
    el = _elasticity_probe(scn, (1e-2, 1e-4, 1e-6), False, None)
    print("naive elasticity:", {k: round(v, 1) for k, v in el.items()})
    assert el["1e-06"] > 10 * el["1e-02"], "expected the naive rule to be discontinuous in price"

    # anti-loophole invariant: no controller may create or destroy flexible
    # energy - every scheduled block is served exactly once.
    scn2 = generate_scenario(4242, "rtp")
    set_capacities(scn2, 1.0)
    energies = []
    for starts in (plan_unmanaged(scn2), plan_tou_greedy(scn2),
                   plan_uniform_random(scn2, np.random.default_rng(0))):
        prof = _block_profile(scn2, starts)
        energies.append(float((prof.sum(axis=1) * DT_H).sum()))
    print(f"scheduled flexible energy across controllers: "
          f"{[round(x, 6) for x in energies]}")
    assert max(energies) - min(energies) < 1e-9, "controllers must serve the same energy"
    print("selfcheck OK")


def main() -> int:
    ap = argparse.ArgumentParser(description="SGAI-DDR benchmark")
    sub = ap.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("experiments")
    e.add_argument("--out", default="results.json")
    e.add_argument("--n-train", type=int, default=900)
    e.add_argument("--n-test", type=int, default=120)
    e.add_argument("--iterations", type=int, default=3000)
    e.add_argument("--batch", type=int, default=8)
    e.add_argument("--policy-reps", type=int, default=8)
    sub.add_parser("selfcheck")
    args = ap.parse_args()
    if args.cmd == "selfcheck":
        selfcheck()
        return 0
    run_experiments(args.out, n_train=args.n_train, n_test=args.n_test,
                    iterations=args.iterations, batch=args.batch,
                    policy_reps=args.policy_reps)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
