"""Verify the rational Heilbronn certificates using only the Python standard library."""
import ast
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import re


def load_certificate(text, n):
    # The data literals are lists, tuples, and integers in both Lean and Python.
    block = text.split(f"def configuration{n} : Data where\n", 1)[1]
    block = block.split(f"theorem certificate{n}", 1)[0]
    fields = re.findall(r"^  (\w+) := (.*?)(?=^  \w+ :=|\Z)", block, re.M | re.S)
    return {name: ast.literal_eval(value.strip()) for name, value in fields}


def det(points):
    (x, y), (u, v), (z, w) = points
    return (u-x)*(w-y) - (v-y)*(z-x)


def negative_gradient(points, triangle, orientation):
    # The determinant is affine in each individual coordinate. Its exact change
    # after adding one grid unit is its corresponding partial derivative.
    vertices = [points[i] for i in triangle]
    baseline = det(vertices)
    row = [0] * (2*len(points))
    for local, vertex in enumerate(triangle):
        for axis in range(2):
            modified = [list(p) for p in vertices]
            modified[local][axis] += 1
            row[2*vertex+axis] = -orientation * (det(modified) - baseline)
    return row


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(data, n, expected_area, expected_slope):
    grid = data["grid"]
    points = data["points"]
    width = 2*n
    require(grid > 0 and len(points) == len(set(points)) == n, "invalid points")
    require(all(0 <= x <= grid for p in points for x in p), "outside square")
    values = [(det([points[i] for i in triple]), triple)
              for triple in combinations(range(n), 3)]
    minimum = min(abs(v) for v, _ in values)
    double_area = Fraction(minimum, grid**2)
    require(minimum == data["area"] and double_area == 2*expected_area, "incorrect minimum")
    rows = [negative_gradient(points, triple, 1 if value > 0 else -1)
            for value, triple in values if abs(value) == minimum]
    active = len(rows)
    require(active == data["active"], "incorrect active set")
    for vertex, point in enumerate(points):
        for axis, position in enumerate(point):
            if position in (0, grid):
                normal = [0]*width
                normal[2*vertex+axis] = -grid if position == 0 else grid
                rows.append(normal)

    slope = Fraction(data["costDen"], data["costNum"])
    require(slope == expected_slope and slope > 0, "incorrect linear loss")
    require(len(data["duals"]) == 2*width, "some signed coordinates missing")
    for case, (denominator, coefficients) in enumerate(data["duals"]):
        require(denominator > 0, "nonpositive denominator")
        total = [0]*width
        cost = 0
        for index, numerator in coefficients:
            require(0 <= index < len(rows) and numerator >= 0, "invalid multiplier")
            total = [old + numerator*entry for old, entry in zip(total, rows[index])]
            if index < active:
                cost += numerator
        target = [0]*width
        target[case//2] = (-1 if case%2 == 0 else 1)*denominator*grid
        require(total == target and cost*slope <= denominator, "invalid coordinate bound")

    h = data["direction"]
    h_den = data["directionDen"]
    require(h_den > 0 and len(h) == width and max(map(abs, h)) == h_den, "invalid direction")
    projected = [Fraction(sum(a*b for a, b in zip(row, h)), grid*h_den) for row in rows]
    require(max(projected[:active]) == slope, "sharpness witness misses its advertised slope")
    require(all(x <= 0 for x in projected[active:]), "direction points outside the square")

    radius = slope / 4
    require(4*radius + 4*radius**2 < double_area, "orientation could change")
    return active, slope, radius


def main():
    # A multilinear function on a cube takes its extrema at corners.
    corners = list(product((-1, 1), repeat=2))
    require(max(abs(det(t)) for t in product(corners, repeat=3)) == 4, "bad remainder bound")
    text = Path(__file__).with_name("FiniteCertificates.lean").read_text()
    for n, area, slope in ((11, Fraction(1,27), Fraction(1,28)),
                           (16, Fraction(7,341), Fraction(26,1023))):
        active, gamma, radius = verify(load_certificate(text, n), n, area, slope)
        print(f"n={n}: area={area}, active={active}, sharp double-area slope={gamma}, radius={radius}")


if __name__ == "__main__":
    main()
