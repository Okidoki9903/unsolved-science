from fractions import Fraction as F
bps = [F(0), F(1, 3), F(8, 15), F(3, 5), F(28, 45), F(2, 3), F(1)]
D = {'A': [F(1)] * 6, 'B': [F(9, 10)] + [F(3, 2)] * 4 + [F(3, 5)],      # hypothetical densities
     'C': [F(3, 2), F(1), F(1, 2), F(3, 2), F(3, 4), F(3, 5)]}
cells = list(zip(bps, bps[1:]))
def val(i, iv):
    return sum(d * max(F(0), min(iv[1], r) - max(iv[0], l)) for d, (l, r) in zip(D[i], cells))
def mark(i, x, w):                                  # y with val(i, (x, y)) == w
    for d, (l, r) in zip(D[i], cells):
        if r > x and d:
            seg = d * (r - max(l, x))
            if seg >= w: return max(l, x) + w / d
            w -= seg
def pick(i, opts):                                  # strict favourite of agent i
    vs = sorted((val(i, o), o) for o in opts)
    assert vs[-1][0] > vs[-2][0]
    return vs[-1][1]
x1 = mark('A', 0, F(1, 3)); x2 = mark('A', x1, F(1, 3))       # A cuts thirds
P = [(F(0), x1), (x1, x2), (x2, F(1))]
top, second = sorted(P, key=lambda p: val('B', p))[:-3:-1]
t = mark('B', top[0], val('B', second))                       # B trims its favourite
trimmed, trim = (top[0], t), (t, top[1])
main = [trimmed if p == top else p for p in P]
hold = {'C': pick('C', main)}
rest = [p for p in main if p != hold['C']]
hold['B'] = trimmed if trimmed in rest else pick('B', rest)
hold['A'] = [p for p in rest if p != hold['B']][0]
T, N = ('B', 'C') if hold['B'] == trimmed else ('C', 'B')
w = val(N, trim) / 3
s1 = mark(N, t, w); s2 = mark(N, s1, w)                       # N cuts the trimming
left = [(t, s1), (s1, s2), (s2, top[1])]
bundle = {i: [hold[i]] for i in 'ABC'}
for i in (T, 'A', N):
    c = pick(i, left) if len(left) > 1 else left[0]
    bundle[i].append(c); left.remove(c)
knife = {x1, x2, t, s1, s2}
segs = sorted((iv, i) for i in 'ABC' for iv in bundle[i])
assert len(knife) == 5 and len(segs) == 6 and all(segs[k][0][1] == segs[k + 1][0][0] for k in range(5))
bounds = [segs[k][0][0] for k in range(1, 6) if segs[k][1] != segs[k - 1][1]]
assert bounds == [F(1, 3), F(3, 5), F(28, 45)]
worth = lambda i, j: sum(val(i, iv) for iv in bundle[j])
assert all(worth(i, i) > worth(i, j) for i in 'ABC' for j in 'ABC' if j != i)
print('knife cuts', sorted(knife), '-> owner boundaries', bounds)
