"""Candidate cubic representatives and isomorphisms for the Lean coverage proof.

Adapted from this project's earlier census. Starting a component at a
new vertex is allowed. Lean checks coverage and the proposed permutations separately.
"""
from itertools import combinations

def bfs(n):
    A = [set() for _ in range(n)]

    def step(i, seen):
        if i == n:
            yield tuple((tuple(sorted(row)) for row in A))
            return
        seen = max(seen, i + 1)
        d = 3 - len(A[i])
        old = [j for j in range(i + 1, seen) if len(A[j]) < 3]
        for k in range(max(0, d - (n - seen)), min(d, len(old)) + 1):
            stop = seen + d - k
            for chosen in combinations(old, k):
                add = chosen + tuple(range(seen, stop))
                for v in add:
                    A[v].add(i)
                    A[i].add(v)
                yield from step(i + 1, stop)
                for v in add:
                    A[v].remove(i)
                    A[i].remove(v)
    yield from step(0, 0)

def ordered(g):
    return all((tuple((x for x in g[i] if x != j)) <= tuple((x for x in g[j] if x != i)) for i, j in combinations(range(len(g)), 2)))

def models(n):
    return [g for g in bfs(n) if ordered(g)]

def iso(g, h):
    """Return a permutation from g to h, or None."""
    n = len(g)
    images = []
    free = set(range(n))

    def extend(v):
        if v == n:
            return tuple(images)
        for w in sorted(free):
            if all(((images[u] in h[w]) == (u in g[v]) for u in range(v))):
                images.append(w)
                free.remove(w)
                p = extend(v + 1)
                if p is not None:
                    return p
                images.pop()
                free.add(w)
        return None
    return extend(0)

def cycles(g):
    """Simple base cycles once each, least vertex first, first step < last."""

    def visit(path):
        for v in g[path[-1]]:
            if v == path[0] and len(path) >= 3 and (path[1] < path[-1]):
                yield path
            elif v > path[0] and v not in path:
                yield from visit(path + (v,))
    for x in range(len(g)):
        yield from visit((x,))

def hits_required(length, triangles, sevens):
    """Least needed number of H7s whose marked edge is off this cycle."""
    low = length + triangles + 2 * sevens
    high = length + 2 * triangles + 6 * sevens
    for k in (16, 8, 4):
        if k <= high:
            return max(0, k - low + 1)
    return 0

def exoo():
    """Petersen with outer vertex 0 split into a triangle 0,10,11."""
    adj = [set() for _ in range(12)]

    def edge(i, j):
        adj[i].add(j)
        adj[j].add(i)
    for i in range(5):
        edge(i + 5, (i + 2) % 5 + 5)
    for i in range(1, 5):
        edge(i, i + 5)
    for i in range(4):
        edge(i, i + 1)
    for i, j in ((10, 4), (11, 5), (0, 10), (0, 11), (10, 11)):
        edge(i, j)
    return tuple((tuple(sorted(s)) for s in adj))
