"""Refine each size tree into a certificate for Census.check.

Where a size assignment leaves several possible marked ports, try each
neighbour. The scores affect the branching order only. A leaf must cite
a cycle checked in Lean or exceed the bound.
"""
from collections import Counter
from graphs import hits_required

def build(r):
    g = r['graph']
    cs = r['cycles']
    chosen = []
    s = [0] * len(g)
    u = {}

    def leaf(i):
        if i not in chosen:
            chosen.append(i)
        return '(.hit ' + str(chosen.index(i)) + ')'

    def hits(ids):
        rules = []
        for i in ids:
            c = cs[i]
            req = hits_required(len(c), sum((s[x] == 3 for x in c)), sum((s[x] == 7 for x in c)))
            if not req:
                continue
            faces = {}
            for j, v in enumerate(c):
                if s[v] == 7:
                    w, = set(g[v]) - {c[j - 1], c[(j + 1) % len(c)]}
                    if v in u:
                        req -= int(u[v] == w)
                    else:
                        faces[v] = w
            if req > len(faces):
                return leaf(i)
            if req > 0:
                rules.append((len(faces) - req, faces))
        if not rules:
            raise ValueError('bad cut')
        scores = Counter()
        for slack, faces in rules:
            for v in faces:
                scores[v] += 100 ** (-slack)
        v = max(scores, key=scores.get)
        children = []
        for w in g[v]:
            u[v] = w
            children.append(hits(ids))
        del u[v]
        return f'(.face {v} ' + ' '.join(map(str, g[v])) + ' ' + ' '.join(children) + ')'

    def rec(t, i):
        if t == 0:
            return '.big'
        if type(t) == int:
            return leaf(t - 1)
        if type(t) == dict:
            return hits(t['cuts'])
        out = []
        for child, j in zip(t, (1, 3, 7)):
            s[i] = j
            out.append(rec(child, i + 1))
        s[i] = 0
        return f'(.split {i} ' + ' '.join(out) + ')'
    tree = rec(r['tree'], 0)
    return ([cs[i] for i in chosen], tree)
