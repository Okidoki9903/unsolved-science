"""ARXB-30010 OP50: front speed of (2.20) u_t = d u_xx - gamma (u u^tau_x)_x + u(1-u), 1D,
conservative finite differences, explicit Euler, exact delay history (u(x,s) = initial step for s <= 0).
Prints the speed of the u = 1/2 level between t = T/2 and T, for each (gamma, tau)."""
import sys, json
import numpy as np

def run(gamma, tau, d=1.0, L=260.0, h=0.1, T=100.0):
    x = np.arange(0, L, h); n = x.size
    dt = 0.2 * h * h / (d + abs(gamma))
    u = np.where(x < 20, 1.0, 0.0)
    lag = int(round(tau / dt)); buf = [u.copy()] * (lag + 1)  # ring buffer of past states
    k = 0; pos = {}
    marks = {T / 2: None, T: None}
    t = 0.0; steps = int(round(T / dt))
    for s in range(1, steps + 1):
        ut = buf[k % (lag + 1)] if lag > 0 else u  # u(x, t - tau)
        um = 0.5 * (u[1:] + u[:-1])
        flux = d * np.diff(u) / h - gamma * um * np.diff(ut) / h   # zero flux at both ends
        div = np.zeros(n); div[:-1] += flux / h; div[1:] -= flux / h
        u = u + dt * (div + u * (1 - u))
        if lag > 0:
            buf[k % (lag + 1)] = u.copy(); k += 1
        t = s * dt
        for m in marks:
            if marks[m] is None and t >= m - 1e-12:
                i = np.argmax(u < 0.5); marks[m] = x[i - 1] + (u[i - 1] - 0.5) / (u[i - 1] - u[i]) * h
    c = (marks[T] - marks[T / 2]) / (T / 2)
    return dict(gamma=gamma, tau=tau, speed=float(c), umax=float(u.max()), umin=float(u.min()))

if __name__ == "__main__":
    rows = []
    for gamma in [-0.9, -0.5, 0.0, 0.5, 0.9]:
        for tau in [0.0, 1.0, 5.0]:
            r = run(gamma, tau); rows.append(r); print(r, flush=True)
    json.dump(rows, open(sys.argv[1] if len(sys.argv) > 1 else "front_speed.json", "w"), indent=1)
