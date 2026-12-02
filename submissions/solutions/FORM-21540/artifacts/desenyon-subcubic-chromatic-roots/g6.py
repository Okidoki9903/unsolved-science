def parse_g6(s):
    s = s.strip(); b = [ord(c) - 63 for c in s]
    n = b[0]; bits = []
    for x in b[1:]:
        bits += [(x >> (5 - i)) & 1 for i in range(6)]
    E = []; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: E.append((i, j))
            k += 1
    return n, E
