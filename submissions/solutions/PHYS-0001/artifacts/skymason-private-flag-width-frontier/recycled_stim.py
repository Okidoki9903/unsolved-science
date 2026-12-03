"""Literal Stim memory for row-batched flags with inclusive physical wire lifetimes."""

from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache

import numpy as np
import stim

from family import check_matrices


ROWS = ("X0", "X1", "Z0", "Z1")
ROLES = ("S", "F1", "F2")
DATA_LABELS = {
    "X0": ("V", "Q00", "Q10"),
    "X1": ("V", "Q01", "Q11"),
    "Z0": ("V", "Q00", "Q01"),
    "Z1": ("V", "Q10", "Q11"),
}


@dataclass
class Timeline:
    calendar: dict
    intervals: dict
    slots: dict
    gates: dict
    reset: dict
    read: dict
    start: int
    stop: int

    @property
    def clocks(self):
        return range(self.start, self.stop + 1)

    @property
    def banks(self):
        return 1 + max(self.slots.values())


def compile_timeline(calendar, slots=None):
    """Compile absolute contact clocks and verify every inclusive bank allocation.

    Calendar pairs on data labels are in [anchor, translated] order. Flag
    pairs supply the two CNOT times. A slot map uses names such as 'X0.F1'
    and zero-based physical bank IDs. Omit it to obtain an optimal coloring
    of the inclusive reset-through-read intervals by the greedy interval rule.
    """
    if isinstance(calendar, Timeline):
        if slots is not None:
            raise ValueError("A compiled timeline already has physical slots")
        return calendar
    if "calendar" in calendar:
        slots = calendar.get("slots") if slots is None else slots
        calendar = calendar["calendar"]
    if set(calendar) != set(ROWS):
        raise ValueError("The calendar must define X0, X1, Z0 and Z1")
    gates, reset, read = defaultdict(list), defaultdict(list), defaultdict(list)
    intervals = {}
    for row in ROWS:
        labels = (*DATA_LABELS[row], "F1", "F2")
        if set(calendar[row]) != set(labels):
            raise ValueError(f"Incorrect neighbor or flag labels for {row}")
        meter_times = []
        for contact in labels:
            pair = calendar[row][contact]
            if len(pair) != 2 or any(type(t) is not int for t in pair):
                raise ValueError(f"{row}.{contact} needs exactly two integer clocks")
            if pair[0] == pair[1]:
                raise ValueError(f"{row}.{contact} uses the same gate clock twice")
            for which,tick in enumerate(pair):
                gates[tick].append((row, contact, which))
            meter_times.extend(pair)
            if contact.startswith("F"):
                intervals[f"{row}.{contact}"] = (min(pair) - 1, max(pair) + 1)
        if len(set(meter_times)) != 10:
            raise ValueError(f"Meter {row} has multiple CNOTs in one clock")
        intervals[f"{row}.S"] = (min(meter_times) - 1, max(meter_times) + 1)

    stop_by_slot = []
    if slots is None:
        slots = {}
        for node, (a,b) in sorted(intervals.items(), key=lambda item: (*item[1], item[0])):
            chosen = next((i for i,old in enumerate(stop_by_slot) if old < a), len(stop_by_slot))
            if chosen == len(stop_by_slot):
                stop_by_slot.append(b)
            else:
                stop_by_slot[chosen] = b
            slots[node] = chosen
    slots = dict(slots)
    if set(slots) != set(intervals) or any(type(s) is not int or s < 0 for s in slots.values()):
        raise ValueError("One nonnegative physical slot is required for every S, F1 and F2")
    occupied = {}
    for node, (a,b) in intervals.items():
        reset[a].append(node)
        read[b].append(node)
        for tick in range(a,b+1):
            key = (slots[node], tick)
            if key in occupied:
                raise ValueError(f"{node} and {occupied[key]} overlap on physical slot {key[0]} at {tick}")
            occupied[key] = node
    return Timeline(calendar, intervals, slots, dict(gates), dict(reset), dict(read),
                    min(a for a,_ in intervals.values()), max(b for _,b in intervals.values()))


@dataclass(frozen=True)
class Fault:
    round: int
    clock: int
    timing: str
    pauli: str
    wire: int


@dataclass
class Memory:
    circuit: object
    order: object
    hx: list
    hz: list
    records: dict
    terminal: list
    references: list
    flags: dict
    syndrome: dict
    resources: dict
    timeline: Timeline


def _block(label):
    return 4 if label == "V" else 2 * int(label[1]) + int(label[2])


def _axis(node):
    row, role = node.split(".")
    return row[0] if role == "S" else ("Z" if row[0] == "X" else "X")


@lru_cache(maxsize=12)
def _data_contacts(period):
    n,hx,hz = check_matrices(period)
    m = n // 5
    contacts = {}
    for row in ROWS:
        checks = hx if row[0] == "X" else hz
        for label in DATA_LABELS[row]:
            block = _block(label)
            identity, shifted = [], []
            for g,sites in enumerate(checks[int(row[1])*m : (int(row[1])+1)*m]):
                a = block*m + g
                pair = [q for q in sites if q // m == block]
                if len(pair) != 2 or a not in pair:
                    raise ValueError("Native check row lost its anchored pair")
                identity.append(a)
                shifted.append(next(q for q in pair if q != a))
            contacts[row,label,0] = identity
            contacts[row,label,1] = shifted
    return n, hx, hz, contacts


def _physical_clocks(period, plan):
    n,hx,hz,contacts = _data_contacts(period)
    m = n // 5
    bank = {name: list(range(n + m*s, n + m*(s+1))) for name,s in plan.slots.items()}
    width = n + plan.banks*m
    layers = []
    all_wires = set(range(width))
    for tick in plan.clocks:
        prep = plan.reset.get(tick, ())
        read = plan.read.get(tick, ())
        pairs = []
        for row,contact,which in plan.gates.get(tick, ()):
            meter = bank[row + ".S"]
            other = bank[row+"."+contact] if contact.startswith("F") else contacts[row,contact,which]
            edges = zip(meter,other) if row[0] == "X" else zip(other,meter)
            for control,target in edges:
                pairs.extend((control, target))
        used = pairs + [q for node in (*prep,*read) for q in bank[node]]
        if len(set(used)) != len(used):
            raise ValueError(f"Physical operations collide at clock {tick}, period {period}")
        layers.append((tick, prep, read, pairs, sorted(all_wires.difference(used))))
    return n, hx, hz, bank, layers


def _resources(n, plan, layers):
    m = n // 5
    live = [sum(a <= tick <= b for a,b in plan.intervals.values()) for tick in plan.clocks]
    cnots = sum(len(pairs) // 2 for _,_,_,pairs,_ in layers)
    idle_data = sum(sum(q < n for q in idle) for _,_,_,_,idle in layers)
    all_idles = sum(len(idle) for _,_,_,_,idle in layers)
    return {
        "data_wires": n, "group_order": m, "ancilla_banks": plan.banks,
        "physical_wires": n+m*plan.banks, "peak_live_ancilla_banks": max(live),
        "round_clocks": len(layers),
        "entangling_clocks": sum(bool(pairs) for _,_,_,pairs,_ in layers),
        "cnots_per_round": cnots, "ancilla_resets_per_round": 12*m,
        "ancilla_readouts_per_round": 12*m, "data_idle_clocks_per_round": idle_data,
        "all_physical_idle_clocks_per_round": all_idles,
    }


def build_memory(period, basis, calendar, slots=None, rounds=2, faults=(), observables=(), *,
                 p=0.0, with_reference=False):
    """Build a literal circuit with destructive ancilla measurements and fresh resets.

    The detector order matches the earlier single-sector projection. 'records'
    maps (round, row type, S/F1/F2) to absolute physical measurement indices.
    Observable supports may be integer masks or iterables of physical data IDs.
    The optional ideal reference extension prepares Bell pairs with all data.
    """
    if basis not in ("X","Z") or rounds < 1 or not 0 <= p < 0.5:
        raise ValueError("Invalid memory basis, round count or noise probability")
    if with_reference and p:
        raise ValueError("The Bell-reference instrument check uses ideal operations")
    plan = compile_timeline(calendar, slots)
    n,hx,hz,bank,layers = _physical_clocks(period, plan)
    resources = _resources(n, plan, layers)
    m, width = n//5, resources["physical_wires"]
    data = list(range(n))
    reference = list(range(width,width+n)) if with_reference else []
    circuit = stim.Circuit()
    at = defaultdict(list)
    for fault in faults:
        if not 0 <= fault.round < rounds or fault.clock not in plan.clocks:
            raise ValueError("Fault does not address an existing round and clock")
        if fault.timing not in ("before","after") or fault.pauli not in ("X","Y","Z") or not 0 <= fault.wire < width:
            raise ValueError("Invalid physical Pauli fault")
        at[fault.round,fault.clock,fault.timing].append(fault)

    def prep(wires, axis):
        circuit.append("RX" if axis == "X" else "R", wires)
        if p:
            circuit.append("Z_ERROR" if axis == "X" else "X_ERROR", wires, p)

    count = 0
    def read(wires, axis):
        nonlocal count
        circuit.append("MX" if axis == "X" else "M", wires, p)
        result = list(range(count,count+len(wires)))
        count += len(wires)
        return result

    if with_reference:
        prep(data,"X")
        prep(reference,"Z")
        circuit.append("CX", [wire for pair in zip(data,reference) for wire in pair])
    else:
        prep(data,basis)
    circuit.append("TICK")
    records = {}
    for r in range(rounds):
        for tick, resets, reads, pairs, idle in layers:
            for fault in at[r,tick,"before"]:
                circuit.append(fault.pauli,[fault.wire])
            for node in resets:
                prep(bank[node],_axis(node))
            if pairs:
                circuit.append("CX",pairs)
                if p:
                    circuit.append("DEPOLARIZE2",pairs,p)
            for node in reads:
                row,role = node.split(".")
                records[r,row,role] = read(bank[node],_axis(node))
            if p and idle:
                circuit.append("DEPOLARIZE1",idle,p)
            for fault in at[r,tick,"after"]:
                circuit.append(fault.pauli,[fault.wire])
            circuit.append("TICK")
    terminal = read(data,basis)
    ref_records = read(reference,basis) if with_reference else []
    ids = 0
    def detect(entries):
        nonlocal ids
        circuit.append("DETECTOR", [stim.target_rec(v-count) for v in entries])
        ids += 1
        return ids-1

    flags = {}
    syndrome = {}
    for r in range(rounds):
        for row in ROWS:
            for role in ("F1","F2"):
                flags[r,row,role] = [detect([v]) for v in records[r,row,role]]
            values = records[r,row,"S"]
            if row[0] == basis and with_reference:
                checks = hx if basis == "X" else hz
                block = int(row[1])*m
                syndrome[r,row] = [
                    detect([v]+[ref_records[q] for q in checks[block+i]]) for i,v in enumerate(values)
                ]
            elif r > 0:
                syndrome[r,row] = [detect([u,v]) for u,v in zip(records[r-1,row,"S"],values)]
            elif row[0] == basis:
                syndrome[r,row] = [detect([v]) for v in values]
    same_rows = (basis+"0",basis+"1")
    checks = hx if basis == "X" else hz
    for j,row in enumerate(same_rows):
        syndrome[rounds,row] = [
            detect([records[rounds-1,row,"S"][g]]+[terminal[q] for q in checks[j*m+g]]) for g in range(m)
        ]
    for k,support in enumerate(observables):
        if isinstance(support, int):
            support = list(mask_bits(support))
        else:
            support = list(support)
        entries = [terminal[q] for q in support]
        if with_reference:
            entries.extend(ref_records[q] for q in support)
        circuit.append("OBSERVABLE_INCLUDE", [stim.target_rec(v-count) for v in entries], k)
    spread = "Z" if basis == "X" else "X"
    order = [i for r in range(rounds+1) for row in same_rows for i in syndrome[r,row]]
    order.extend(i for r in range(rounds) for role in ("F1","F2") for row in (spread+"0",spread+"1")
                 for i in flags[r,row,role])
    if len(set(order)) != (3*rounds+1)*2*m or count != circuit.num_measurements:
        raise ValueError("Missing or repeated detector/readout")
    expected_measurements = rounds*12*m+n+len(reference)
    if count != expected_measurements or circuit.num_qubits != width+len(reference):
        raise ValueError("Physical Stim wire or measurement count disagrees with allocation")
    return Memory(circuit,np.asarray(order,dtype=np.int32),hx,hz,records,terminal,ref_records,
                  flags,syndrome,resources,plan)


def mask_bits(word):
    while word:
        low = word & -word
        yield low.bit_length()-1
        word ^= low


def logical_masks(n, matching_checks, opposite_checks):
    """A basis of ker(opposite_checks) modulo the span of matching_checks."""
    def insert(span, word):
        while word:
            pivot = word.bit_length()-1
            if pivot not in span:
                span[pivot] = word
                return True
            word ^= span[pivot]
        return False

    opposite, matching = {}, {}
    for row in opposite_checks:
        insert(opposite,sum(1<<q for q in row))
    for row in matching_checks:
        insert(matching,sum(1<<q for q in row))
    k = n - len(opposite) - len(matching)
    result = []
    pivots = sorted(opposite)
    for free in range(n):
        if free in opposite:
            continue
        word = 1 << free
        for q in pivots:
            if (opposite[q] & word).bit_count() % 2:
                word ^= 1 << q
        if insert(matching,word):
            result.append(word)
    if len(result) != k:
        raise ValueError("The CSS checks have an inconsistent logical quotient")
    return result
