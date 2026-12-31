#!/usr/bin/env python3
"""Finite checks for weighted directed distance preservers with few pairs.

Run: python3 -I -B -W error verify.py
All distance and certificate comparisons use integers or exact fractions.
The program uses only the Python standard library and needs no input files.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import permutations, product
from math import factorial, gcd, isqrt
from random import Random


def check(test, message):
    if not test:
        raise AssertionError(message)


def edges(row):
    return zip(row, row[1:])


# ---------- Exact rational feasibility and alternative certificates ----------

def add(row, j, amount):
    """Accumulate in a sparse dictionary, keeping no explicit zeros."""
    new = row.get(j, 0) + amount
    if new:
        row[j] = new
    else:
        row.pop(j, None)


def simplex(nvar, matrix, rhs):
    """Maximize sum x subject to A x <= b, x >= 0, b >= 0.

    A sparse primal dictionary, with Bland's entering and leaving rules.
    The original slack variables give the dual multipliers. Recheck both
    solutions against the unpivoted data before returning.
    """
    check(len(matrix) == len(rhs) and min(rhs, default=0) >= 0, "initial basis")
    rows = [{j: Q(a) for j, a in r.items() if a} for r in matrix]
    b = list(map(Q, rhs))
    basis = [nvar + r for r in range(len(rows))]
    profit = {j: Q(1) for j in range(nvar)}
    value = Q(0)
    # basic[r] = b[r] - rows[r] . nonbasic, obj = value + profit . nonbasic
    while True:
        col = min((j for j, c in profit.items() if c > 0), default=None)
        if col is None:
            break
        candidates = [(b[r] / row[col], basis[r], r)
                      for r, row in enumerate(rows) if row.get(col, 0) > 0]
        check(candidates, "unbounded LP")
        new_b, leaving, r = min(candidates)
        pivot = rows[r]
        scale = pivot.pop(col)
        pivot[leaving] = Q(1)
        pivot = {j: a / scale for j, a in pivot.items()}
        rows[r], b[r], basis[r] = pivot, new_b, col
        for t, row in enumerate(rows):
            if t == r or col not in row:
                continue
            c = row.pop(col)
            b[t] -= c * new_b
            for j, a in pivot.items():
                add(row, j, -c * a)
        c = profit.pop(col)
        value += c * new_b
        for j, a in pivot.items():
            add(profit, j, -c * a)

    x = [Q(0)] * nvar
    for j, a in zip(basis, b):
        if j < nvar:
            x[j] = a
    dual = [-profit.get(nvar + r, Q(0)) for r in range(len(matrix))]
    check(all(a >= 0 for a in x + dual), "nonnegative primal/dual")
    lhs = [Q(0)] * nvar
    for a, c, y in zip(matrix, rhs, dual):
        check(sum(x[j] * u for j, u in a.items()) <= c, "primal inequality")
        for j, u in a.items():
            lhs[j] += y * u
    check(all(a >= 1 for a in lhs), "dual inequality")
    check(sum(x) == value == sum(a * y for a, y in zip(rhs, dual)), "duality")
    return value, x, dual


def capacities(paths):
    check(paths and all(len(r) >= 2 and len(set(r)) == len(r) for r in paths),
          "expected nontrivial simple paths")
    return Counter(e for r in paths for e in edges(r))


def check_primal(paths, flow, expected):
    """Test a fractional rerouting in the original, uneliminated formulation."""
    cap = capacities(paths)
    loads = Counter()
    off = 0
    check(len(flow) == len(paths), "flow length")
    for row, f in zip(paths, flow):
        own, bal = set(edges(row)), Counter()
        for e, a in f.items():
            check(e in cap and a >= 0, "flow support or sign")
            u, v = e
            bal[u] += a
            bal[v] -= a
            loads[e] += a
            if e not in own:
                off += a
        bal[row[0]] -= 1
        bal[row[-1]] += 1
        check(not any(bal.values()), "commodity imbalance")
    check(all(loads[e] <= c for e, c in cap.items()), "overloaded arc")
    check(off == expected, "off-path objective")
    return loads


def check_metric(paths, weights, phi):
    """The unit-slack LP certificate, tested for each path and every arc."""
    check(set(weights) == set(capacities(paths)), "wrong metric support")
    check(all(w >= 1 for w in weights.values()), "nonpositive length")
    check(len(phi) == len(paths), "potential count")
    for row, h in zip(paths, phi):
        own = set(edges(row))
        for e, w in weights.items():
            u, v = e
            gap = w + h[u] - h[v]
            check(gap == 0 if e in own else gap >= 1, "invalid reduced cost")


def solve(paths):
    """Return (max_off, flow, metric), with metric = (weights, potentials)
    if the optimum is zero, and None if a rerouting precludes uniqueness.

    Variables are off-path flows. On a path arc after a prefix S the flow
    equals 1 + (off-path inflow minus outflow of S). The remaining balance
    equations are those at vertices outside the path.
    """
    cap = capacities(paths)
    arc_list = list(cap)
    constraints = {e: {} for e in cap}
    matrix = list(constraints.values())
    rhs = [0] * len(matrix)
    outside = []
    columns = []
    for row in paths:
        pos = {v: t for t, v in enumerate(row)}
        own = list(edges(row))
        on_path = set(own)
        delta = [{} for _ in own]
        out = defaultdict(dict)
        for e in arc_list:
            if e in on_path:
                continue
            u, v = e
            col = len(columns)
            columns.append((u, v))
            add(constraints[e], col, 1)
            for z, sign in ((u, -1), (v, 1)):
                if z in pos:
                    for t in range(pos[z], len(own)):
                        add(delta[t], col, sign)
                        add(constraints[own[t]], col, sign)
                else:
                    add(out[z], col, -sign)
        for line in delta:
            matrix.append({j: -a for j, a in line.items()})
            rhs.append(1)
        indexes = {}
        for z, line in out.items():
            indexes[z] = len(matrix)
            matrix.extend((line, {j: -a for j, a in line.items()}))
            rhs.extend((0, 0))
        outside.append(indexes)
    value, x, dual = simplex(len(columns), matrix, rhs)
    flows = []
    col = 0
    for row in paths:
        own = set(edges(row))
        f, net = {}, Counter()
        for e in arc_list:
            if e in own:
                continue
            check(e == columns[col], "column order")
            a = x[col]
            col += 1
            if a:
                f[e] = a
                net[e[0]] -= a
                net[e[1]] += a
        a = Q(1)
        for u, v in edges(row):
            a += net[u]
            f[u, v] = a
        flows.append(f)
    check_primal(paths, flows, value)
    if value:
        return value, flows, None

    # Recover a metric from the zero-cost dual. Nonnegativity multipliers
    # for the own arcs vanish because their RHS is 1.
    w = dict(zip(arc_list, dual))
    phi = []
    for row, indexes in zip(paths, outside):
        h = {z: dual[t] - dual[t + 1] for z, t in indexes.items()}
        h[row[-1]] = Q(0)
        for u, v in reversed(list(edges(row))):
            h[u] = h[v] - w[u, v]
        phi.append(h)
    # Every simple cycle has w-length >= 1, since it leaves each chain.
    # Reweight N*w by a common shortest-distance potential for N*w - 1.
    d = {v: Q(0) for e in w for v in e}
    n = len(d)
    for _ in range(n - 1):
        for (u, v), a in w.items():
            d[v] = min(d[v], d[u] + n * a - 1)
    w = {(u, v): n * a + d[u] - d[v] for (u, v), a in w.items()}
    phi = [{v: n * h[v] - d[v] for v in d} for h in phi]
    check_metric(paths, w, phi)
    return value, flows, (w, phi)


# ---------- Product construction and its explicit LP witness ----------

def constants(k, q):
    m = 4 * k * k * q
    return m, 4 * m * q


def slope(k, i, j):
    check(i != j, "free coordinate has no slope")
    return (j - i) % k - 1


def digit(k, m, i, j, x, y):
    if i == j:
        return -m * x
    a = slope(k, i, j)
    return -(2 * a + 1) * y - a * a * x


def count_paths(k, q):
    # The image of y + a*x is an interval for a <= q. Otherwise the q
    # translated intervals are disjoint. The latter case is for stress tests.
    p = k
    for a in range(k - 1):
        p *= min(q * q, (a + 1) * (q - 1) + 1)
    return p


def parameters(n):
    """Choose maximal k with (k!)**(2*k) <= n, then floor the (2*k)-th root."""
    if n < 16:
        raise ValueError("the two-color example needs at least 16 vertices")
    k = 2
    while factorial(k + 1) ** (2 * k + 2) <= n:
        k += 1
    lo = factorial(k)
    hi = 2 * lo
    while hi ** (2 * k) <= n:
        lo, hi = hi, 2 * hi
    while hi > lo + 1:
        mid = (hi + lo) // 2
        if mid ** (2 * k) <= n:
            lo = mid
        else:
            hi = mid
    return k, lo


def construct(k, q):
    """Materialize a small instance. Use product_step for very large graphs."""
    m, base = constants(k, q)
    groups = [defaultdict(list) for _ in range(k)]
    potential = []
    for v, point in enumerate(product(range(q), repeat=2 * k)):
        blocks = tuple(zip(point[::2], point[1::2]))
        raw = []
        for j in range(k):
            key, order, h = [], [], 0
            for i, (x, y) in enumerate(blocks):
                if i == j:
                    order.extend((-x, y))
                else:
                    key.append(y + slope(k, i, j) * x)
                    order.append(x)
                h = h * base + digit(k, m, i, j, x, y)
            groups[j][tuple(key)].append((tuple(order), v))
            raw.append(h)
        total = sum(raw)
        potential.append(tuple(k * a - total for a in raw))
    rows = []
    for j, group in enumerate(groups):
        for marks in group.values():
            marks.sort()
            check(all(a[0] < b[0] for a, b in edges(marks)), "order ties")
            rows.append((j, tuple(v for _, v in marks)))
    return rows, potential


def product_step(k, q, j, u):
    """Random access to a single color's outgoing (vertex, weight), or None.

    Vertices are base-q integers with digits x0,y0,...,x(k-1),y(k-1).
    Compute a lexicographic successor without sorting or storing a chain.
    Colors use zero-based indices here and throughout the program.
    """
    check(0 <= j < k and 0 <= u < q ** (2 * k), "step parameters")
    m, base = constants(k, q)
    change = [0] * k
    v, place, power = u, 1, 1
    for i in reversed(range(k)):
        u, y = divmod(u, q)
        u, x = divmod(u, q)
        if i == j:
            r = (q - 1 - x) * q + y + 1
            carry = r == q * q
            x1, y1 = divmod(r % (q * q), q)
            x1 = q - 1 - x1
        else:
            a = slope(k, i, j)
            carry = x == q - 1 or y < a
            # If this line has ended, rewind to its leftmost point.
            back = x if a == 0 else min(x, (q - 1 - y) // a)
            dx = -back if carry else 1
            x1, y1 = x + dx, y - a * dx
        dx, dy = x1 - x, y1 - y
        check(0 <= x1 < q and 0 <= y1 < q, "successor outside grid")
        v += (q * dx + dy) * place
        for l in range(k):
            change[l] += power * digit(k, m, i, l, dx, dy)
        if not carry:
            check(all(l == j or d < change[j] for l, d in enumerate(change)),
                  "successor potential")
            return v, k * change[j] - sum(change)
        place *= q * q
        power *= base
    return None


def large_steps():
    """Exercise every possible first differing grid in large factorial cores."""
    tested = 0
    for k in (4, 6, 10, 20):
        q = factorial(k)
        for j, first in product(range(k), repeat=2):
            u = 0
            for i in range(k):
                if i == first:
                    x, y = (q - 1 if i == j else 0), q - 1
                else:
                    x, y = (0, q - 1) if i == j else (q - 1, 0)
                u = (u * q + x) * q + y
            v, w = product_step(k, q, j, u)
            block = q ** (2 * (k - first - 1))
            check(u // block != v // block and w >= k - 1, "large increment")
            check(u // (block * q * q) == v // (block * q * q), "prefix")
            tested += 1
    print("PASS %d random-access arcs with q=k! through k=20" % tested)


def dijkstra(adj, s):
    """Positive lengths. Count shortest paths up to two, independently of LP."""
    dist = {s: 0}
    ways = {s: 1}
    prev = {}
    heap = [(0, s)]
    while heap:
        dv, v = heappop(heap)
        if dv != dist[v]:
            continue
        for u, w in adj[v]:
            alt = dv + w
            old = dist.get(u)
            if old is None or alt < old:
                dist[u] = alt
                ways[u] = ways[v]
                prev[u] = v
                heappush(heap, (alt, u))
            elif old == alt:
                ways[u] = 2
    return dist, ways, prev


def product_check(k, q, expand=False, optimize=False, all_distances=False):
    rows, h = construct(k, q)
    n, p = len(h), len(rows)
    _, base = constants(k, q)
    weight_bound = k * base ** k
    check(n == q ** (2 * k) and p == count_paths(k, q), "product counts")
    check(p <= factorial(k) * q ** (k - 1), "demand estimate")
    if q >= factorial(k):
        check(p <= isqrt(n), "demand budget")
    ends = set()
    positions = [[-1] * n for _ in range(k)]
    weights = {}
    adj = [[] for _ in range(n)]
    for j, row in rows:
        check(len(row) >= q * q, "free grid missing")
        pair = row[0], row[-1]
        check(pair not in ends, "duplicate demand")
        ends.add(pair)
        for t, v in enumerate(row):
            check(positions[j][v] == -1, "intersecting paths of one color")
            positions[j][v] = t
        for u, v in edges(row):
            check((u, v) not in weights, "duplicate arc")
            w = h[v][j] - h[u][j]
            check(k - 1 <= w < weight_bound, "length bounds")
            # Compressed certificate. One winning potential per color.
            for l in range(k):
                if l != j:
                    check(w + h[u][l] - h[v][l] >= k, "foreign arc not strict")
            check(product_step(k, q, j, u) == (v, w), "implicit arc mismatch")
            weights[u, v] = w
            adj[u].append((v, w))
        check(product_step(k, q, j, row[-1]) is None, "implicit chain end")
    check(all(min(z) >= 0 and max(z) < n for z in positions), "partition")
    check(len(weights) == k * n - p, "arc count")
    check(ends.isdisjoint(weights), "arc endpoints repeat an original pair")
    # Each chain owns all of its arcs. Exactly its first vertex is unmarked.
    deg = [sum(t != 0 for t in z) for z in zip(*positions)]
    check(sum(deg) == len(weights) and deg.count(k) >= n - p, "owned heads")
    if k >= 3:
        # Iterative reachability in both orientations, independent of weights.
        for reverse in (False, True):
            nxt = [[] for _ in range(n)]
            for u, v in weights:
                if reverse:
                    u, v = v, u
                nxt[u].append(v)
            seen, stack = {0}, [0]
            while stack:
                for v in nxt[stack.pop()]:
                    if v not in seen:
                        seen.add(v)
                        stack.append(v)
            check(len(seen) == n, "not strongly connected")
        del nxt, seen, stack
    if expand:
        # Every LP constraint for every demand, including the other paths
        # of the same color. This is intentionally separate from the solver.
        scaled = {e: n * w for e, w in weights.items()}
        for j, row in rows:
            own = set(row)
            psi = [n * z[j] - (0 if v in own else positions[j][v])
                   for v, z in enumerate(h)]
            chain = set(edges(row))
            for e, w in scaled.items():
                u, v = e
                gap = w + psi[u] - psi[v]
                if gap == 0:
                    check(e in chain, "foreign arc tight")
                else:
                    check(gap >= 1 and e not in chain, "wrong LP margin")
    added = 0
    if expand and p < isqrt(n):
        for j, row in rows:
            # Extra one-arc demands on the first links of distinct chains.
            e0 = row[0], row[1]
            check(e0 not in ends, "repeated padding demand")
            ends.add(e0)
            psi = [n * z[j] - positions[j][v] for v, z in enumerate(h)]
            for v in row[1:]:
                psi[v] += 1  # do not count the first arc of this chain
            for e, w in scaled.items():
                u, v = e
                gap = w + psi[u] - psi[v]
                check(gap == 0 if e == e0 else gap >= 1, "padding LP margin")
            added += 1
            if len(ends) == isqrt(n):
                break
        check(len(ends) == isqrt(n), "padded example demand count")
    if optimize:
        value, _, metric = solve([r for _, r in rows])
        check(value == 0 and metric is not None, "product LP")
    if all_distances:
        # Dijkstra covers only generating paths. The extra one-arc pairs
        # were checked by their individual reduced costs above.
        for _, row in rows:
            dist, count, pred = dijkstra(adj, row[0])
            check(count[row[-1]] == 1, "tied shortest path")
            check(all(pred.get(v) == u for u, v in edges(row)), "wrong geodesic")
            check(dist[row[-1]] == sum(weights[e] for e in edges(row)), "cost")
    tests = ["integer certificate"]
    if k >= 3:
        tests.append("one SCC")
    if expand:
        tests.append("all path/arc inequalities")
    if added:
        tests.append("%d added pairs by reduced costs" % added)
    if optimize:
        tests.append("simplex optimum 0")
    if all_distances:
        tests.append("Dijkstra on all %d original generating paths" % p)
    print("PASS product k=%d q=%d n=%d p=%d floor_sqrt=%d arcs=%d (%s)"
          % (k, q, n, p, isqrt(n), len(weights), ", ".join(tests)), flush=True)


def digit_checks():
    """Exhaust all allowed first-block differences for these parameters."""
    cases = 0
    for k, q in [(2, 2), (3, 6), (4, 24), (5, 120), (7, 12), (12, 4)]:
        m, base = constants(k, q)
        check(2 * m * (q - 1) < base - 1, "suffix domination")
        for i in range(k):
            check({slope(k, i, j) for j in range(k) if j != i}
                  == set(range(k - 1)), "slope set")
            for j in range(k):
                check(-m * (q - 1) <= digit(k, m, i, j, q - 1, q - 1) <= 0,
                      "digit range")
                if i == j:
                    steps = ((x, y) for x in range(1 - q, 1)
                             for y in range(1 - q, q) if x < 0 or y > 0)
                else:
                    a = slope(k, i, j)
                    steps = ((x, -a * x) for x in range(1, q) if a * x < q)
                for dx, dy in steps:
                    z = [digit(k, m, i, l, dx, dy) for l in range(k)]
                    check(all(z[j] > x for l, x in enumerate(z) if l != j),
                          "first-block comparison")
                    cases += 1
    for k in range(2, 81):
        q = factorial(k)
        p = count_paths(k, q)
        n = q ** (2 * k)
        check(p <= isqrt(n) and k * n - p >= (k - 1) * n, "symbolic counts")
        check((q + 1) ** (2 * k) <= 2 * n or k < 4, "integer rounding")
    for k in range(2, 33):
        start = factorial(k) ** (2 * k)
        stop = factorial(k + 1) ** (2 * k + 2)
        for n in [start, start + 1, (start + stop) // 2, stop - 1]:
            j, q = parameters(n)
            core, p = q ** (2 * j), count_paths(j, q)
            check(j == k and core <= n < (q + 1) ** (2 * j), "rounded core")
            check(p <= isqrt(core) <= isqrt(n) <= j * core - p, "padding")
    print("PASS %d first-block comparisons, 79 factorial sizes, 124 rounded cores"
          % cases)


# ---------- Controls for the distinction between order and metric ----------

def primitive_grid(side):
    rows = []
    for dx, dy in product(range(side), repeat=2):
        if gcd(dx, dy) != 1:
            continue
        for x, y in product(range(side), repeat=2):
            if x >= dx and y >= dy:
                continue
            r = []
            while x < side and y < side:
                r.append(side * x + y)
                x, y = x + dx, y + dy
            if len(r) > 1:
                rows.append(tuple(r))
    return rows


def affine(q, layers):
    return [tuple(b * q + (y - b * x) % q for b in range(layers))
            for x, y in product(range(q), repeat=2)]


def affine_control(q, layers):
    """Balanced competitor. Every consecutive-layer arc changes for each row."""
    paths = affine(q, layers)
    check(layers % 2 == 1 and 3 <= layers <= q, "odd number of layers")
    pairs = set()
    for r in paths:
        for t, u in enumerate(r):
            for v in r[t + 1:]:
                check((u, v) not in pairs, "ordered collision")
                pairs.add((u, v))
    competing = []
    for r in paths:
        alt = tuple(b * q + (v + b % 2) % q for b, v in enumerate(r))
        check((alt[0], alt[-1]) == (r[0], r[-1]), "changed endpoints")
        competing.append(Counter(edges(alt)))
    cap = capacities(paths)
    optimum = sum(cap.values())  # off-path volume cannot exceed total capacity
    check(len(cap) == q * q * (layers - 1), "affine support")
    check(check_primal(paths, competing, optimum) == cap, "arc loads")
    if q == 3:
        check(solve(paths)[0] == optimum, "affine simplex")
    print("PASS affine q=%d layers=%d ordered consistent, metric infeasible,"
          " exact max off-path=%d" % (q, layers, optimum))


def random_routes(seed):
    """A directed ring with random weighted chords and exact binary tie breaks."""
    rng = Random(seed)
    n = 9
    adj = [[] for _ in range(n)]
    arcs = {}
    for u in range(n):
        arcs[u, (u + 1) % n] = rng.randrange(1, 4)
        for j in range(2, n):
            if rng.randrange(5) == 0:
                arcs[u, (u + j) % n] = rng.randrange(3, 12)
    for t, ((u, v), w) in enumerate(arcs.items()):
        adj[u].append((v, (w << len(arcs)) + (1 << t)))
    routes = []
    for u in range(n):
        _, count, prev = dijkstra(adj, u)
        for v in range(n):
            if v == u:
                continue
            check(count[v] == 1, "tie after perturbation")
            r = [v]
            while r[-1] != u:
                r.append(prev[r[-1]])
            routes.append(tuple(reversed(r)))
    rng.shuffle(routes)
    # Prefer lengths near sqrt(n). In a tie, prefer more new arcs.
    used, paths, owned = set(), [], []
    for _ in range(n):
        r = min(routes, key=lambda z: (abs(len(z) - 1 - isqrt(n)),
                                      -len(set(edges(z)) - used)))
        routes.remove(r)
        paths.append(r)
        new = set(edges(r)) - used
        used.update(new)
        owned.append(len(new))
    return n, paths, owned


def three_vertex_check():
    """Compare the LP to an elementary classification, with distinct demands."""
    pairs = list(permutations(range(3), 2))
    feasible = 0
    for states in product(range(3), repeat=6):
        if not any(states):
            continue
        paths = [(u, v) if s == 1 else (u, 3 - u - v, v)
                 for (u, v), s in zip(pairs, states) if s]
        arcs = set(e for r in paths for e in edges(r))
        # A direct arc and a prescribed two-step path with its endpoints
        # violate subpath uniqueness. If none conflict, unit lengths work.
        conflict = any(len(r) == 3 and (r[0], r[-1]) in arcs for r in paths)
        value, _, _ = solve(paths)
        check((value > 0) == conflict, "three-vertex classification")
        feasible += (value == 0)
    print("PASS all 728 nonempty three-vertex systems, %d feasible" % feasible)


def controls():
    val, _, _ = simplex(2, [{0: 2, 1: 1}, {0: 1, 1: 2}], [1, 1])
    check(val == Q(2, 3), "fractional optimizer")
    check(solve([(0, 1, 2), (0, 2)])[0] == 3, "inconsistent subpath")
    check(solve([(0, 1, 2), (3, 1, 2)])[0] == 0, "common suffix")
    check(solve([(0, 1, 2), (2, 1, 0)])[0] == 0, "reverse order")
    grid = primitive_grid(3)
    check(solve(grid)[0] == 0, "primitive grid")
    print("PASS exact simplex, shared arcs, reverse order and primitive grid"
          " (%d paths, optimum 0)" % len(grid))
    affine_control(3, 3)
    affine_control(7, 3)
    affine_control(13, 5)
    for seed in (31, 127, 2026):
        n, paths, owned = random_routes(seed)
        check(solve(paths)[0] == 0, "random metric LP")
        counts = []
        for t in (1, 2, 4, 8):
            nt = sum(r >= t for r in owned)
            trial = Q(n * n, t ** 3) + Q(n, t)
            counts.append(nt)
            check(nt <= trial, "finite dyadic benchmark exceeded")
        print("PASS random seed=%d n=p=%d exact max off-path=0,"
              " N(1,2,4,8)=%s" % (seed, n, tuple(counts)))


def main():
    three_vertex_check()
    controls()
    digit_checks()
    large_steps()
    product_check(2, 2, expand=True, optimize=True, all_distances=True)
    product_check(3, 6, expand=True, all_distances=True)
    product_check(4, 3)
    product_check(5, 2, expand=True)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
