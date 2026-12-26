"""Untrusted clause generation for the two independent graph arguments."""
from itertools import combinations
import subprocess
import graphs
import pack

def degrees(n, t):
    """Exact degree two below t, degree three at all remaining vertices."""
    edges = list(combinations(range(n), 2))
    E = {e: i + 1 for i, e in enumerate(edges)}

    def edge(i, j):
        return E[min(i, j), max(i, j)]
    cs = []
    labels = []
    for i in range(n):
        rest = [z for z in range(n) if z != i]
        r = 2 if i < t else 3
        for a in combinations(rest, r - 1):
            cs.append([edge(i, j) for j in rest if j not in a])
            labels.append((1 << 20) + i + 32 * a[0] + 1024 * a[-1])
        for a in combinations(rest, r + 1):
            cs.append([-edge(i, j) for j in a])
            labels.append((6 << 20) + i + sum((x << (4 * j + 4) for j, x in enumerate(a))))
    return edges, E, edge, cs, labels


def terminals(n, solver, directory):
    """Block squares directly, then add 8-cycles from candidate models."""
    t = n - 8
    d = directory / f'Order{n}'
    d.mkdir(exist_ok=True)
    edges, E, edge, cs, labels = degrees(n, t)
    for a, b, c, f in combinations(range(n), 4):
        for x, y, z in [(b, c, f), (b, f, c), (c, b, f)]:
            cs.append([-edge(a, x), -edge(x, y), -edge(y, z), -edge(z, a)])
            labels.append((2 << 20) + a + 32 * x + 1024 * y + 32768 * z)
    for i in range(n - 1):
        if i == t - 1:
            continue
        for k in range(n):
            if k in (i, i + 1):
                continue
            cs.append([-edge(i + 1, k), edge(i, k)] + [edge(i, u) for u in range(k) if u not in (i, i + 1)])
            labels.append((4 << 20) + 32 * i + k)

    def block(p):
        cs.append([-edge(a, b) for a, b in zip(p, p[1:] + p[:1])])
        labels.append((len(p) << 60) + sum((x << (5 * i) for i, x in enumerate(p))))
    assert {x >> 20 for x in labels} == {1, 2, 4, 6}
    for _ in range(400):
        (d / 'g.cnf').write_text(f'p cnf {len(edges)} {len(cs)}\n' + ''.join((' '.join(map(str, c)) + ' 0\n' for c in cs)))

        def run(*args):
            return subprocess.run([str(solver), '-q', *args], cwd=d, timeout=20, capture_output=True, text=True)
        r = run('g.cnf')
        if r.returncode == 20:
            break
        assert r.returncode == 10
        M = {int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
        A = [[j for j in range(n) if i != j and edge(i, j) in M] for i in range(n)]
        prev = len(cs)

        def add(p):
            if len(p) == 8:
                if p[0] in A[p[-1]] and p[1] < p[-1]:
                    block(p)
                return
            for v in A[p[-1]]:
                if v > p[0] and v not in p:
                    add(p + [v])
        for i in range(n):
            add([i])
        if prev == len(cs):
            raise RuntimeError(('counterexample', A))
    else:
        raise RuntimeError('bounded refinement exhausted')
    assert all((x >> 20 in (1, 2, 4, 6) or x >> 60 == 8 for x in labels))
    assert run('--lrat', '--no-binary', 'g.cnf', 'g.lrat').returncode == 20
    db, core, pf = pack.parse(d, edges)
    return (db, [labels[i] for i in core], pf)

def bases(n, solver, directory):
    """Exclude all ordered cubic models in our list and refute the remainder.

    There is no short-cycle filter. Each model clause must ultimately carry
    a permutation and inverse to a representative in the design search.
    """
    t = 0
    d = directory / f'Cubic{n}'
    d.mkdir(exist_ok=True)
    edges, E, edge, cs, labels = degrees(n, t)
    for i, j in combinations(range(n), 2):
        if (i < t) != (j < t):
            continue
        for k in range(n):
            if k in (i, j):
                continue
            prev = [u for u in range(k) if u not in (i, j)]
            for z in range(1 << len(prev)):
                cs.append([-edge(j, k), edge(i, k)] + [edge(i, u) if z >> r & 1 else -edge(j, u) for r, u in enumerate(prev)])
                labels.append((4 << 20) + 32 * i + k + 1024 * j)
    models = graphs.models(n)
    for a, A in enumerate(models):
        cs.append([-k if y in A[x] else k for (x, y), k in E.items()])
        labels.append((7 << 20) + a)
    (d / 'g.cnf').write_text(f'p cnf {len(edges)} {len(cs)}\n' + ''.join((' '.join(map(str, c)) + ' 0\n' for c in cs)))

    def run(*args):
        return subprocess.run([str(solver), '-q', *args], cwd=d, timeout=20, capture_output=True, text=True)
    assert run('--lrat', '--no-binary', 'g.cnf', 'g.lrat').returncode == 20
    db, core, pf = pack.parse(d, edges)
    return (db, [labels[i] for i in core], pf, models)
