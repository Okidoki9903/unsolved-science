"""Static five-block matrices and witnesses for the finite distance controls."""
CODES = {
    "d11": {
        "prime": 53, "complement_order": 52, "action": 2,
        "A": [1113, 1167], "B": [159, 213], "distance": 11,
        "X_witness": [159, 318, 441, 685, 700, 859, 2969, 3197, 3282, 3297, 3615],
        "Z_witness": [583, 966, 1113, 1606, 2113, 2226, 5512, 6007, 6095, 6544, 7701],
    },
    "d12": {
        "prime": 67, "complement_order": 66, "action": 2,
        "A": [1541, 2078], "B": [67, 872], "distance": 12,
        "X_witness": [0, 67, 149, 821, 888, 955, 3737, 4355, 4489, 4571, 5176, 5377],
        "Z_witness": [0, 1340, 1541, 2658, 2881, 3424, 3890, 9152, 9932, 10385, 10721, 11247],
    },
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def generate(code):
    p, h, c = (code[key] for key in ("prime", "complement_order", "action"))
    powers = [pow(c, i, p) for i in range(h)]
    check(len(set(powers)) == h and pow(c, h, p) == 1, "wrong action order")
    m = p*h
    def product(a, b):
        i, r = divmod(a, p)
        j, s = divmod(b, p)
        return ((i+j) % h)*p + (r+powers[i]*s) % p
    def inverse(a):
        i, r = divmod(a, p)
        return ((-i) % h)*p + (-powers[-i % h]*r) % p
    a, b = code["A"], code["B"]
    hx, hz = [], []
    for j in range(2):
        for g in range(m):
            x = [4*m+g, 4*m+product(g,inverse(b[j]))]
            z = [4*m+g, 4*m+product(inverse(a[j]),g)]
            for i in range(2):
                x.extend(((2*i+j)*m+g, (2*i+j)*m+product(a[i],g)))
                z.extend(((2*j+i)*m+g, (2*j+i)*m+product(g,b[i])))
            hx.append(sorted(x))
            hz.append(sorted(z))
    return 5*m,hx,hz

