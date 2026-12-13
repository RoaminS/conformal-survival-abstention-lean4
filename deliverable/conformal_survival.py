# Copyright 2026 Romain Kocupyr.
# SPDX-License-Identifier: Apache-2.0
"""Exact finite-law certificates and selected split calibration. Synthetic use only."""
from fractions import Fraction as F
from math import isqrt


def require(ok, label):
    if not ok:
        raise ValueError(label)


def law(p):
    require(bool(p) and all(isinstance(x, (int, F)) and x >= 0 for x in p)
            and sum(p) == 1, "probability")


def mean(p, y):
    law(p)
    require(len(p) == len(y), "length")
    return sum(F(w)*x for w, x in zip(p, y))


def step(u, alpha):
    require(0 < alpha < 1 and 0 < u <= 1, "level")
    return F(1)/alpha if u <= alpha else F(0)


def calibrator(grid, f, alpha, p=None):
    """p is the pmf of a super-uniform variable supported on grid."""
    require(0 < alpha < 1, "alpha")
    require(bool(grid) and grid[-1] == 1 and grid[0] > 0
            and all(a < b for a, b in zip(grid, grid[1:])), "grid")
    w = [b-a for a, b in zip([F(0)]+list(grid), grid)]
    require(len(f) == len(grid) and min(f) >= 0
            and all(a >= b for a, b in zip(f, f[1:])), "shape")
    require(mean(w, f) <= 1, "budget")
    if p is not None:
        law(p)
        require(len(p) == len(w) and all(sum(p[:i+1]) <= u
                for i, u in enumerate(grid)), "superuniform")
        require(mean(p, f) <= 1, "expectation")
    return max([F(0)]+[u for u, e in zip(grid, f) if alpha*e >= 1])


def selective(p, s, loss, e, alpha):
    require(0 < alpha < 1 and len(p) == len(s) == len(loss) == len(e), "inputs")
    require(all(i in (0, 1) for i in s) and mean(p, s) > 0, "selection")
    require(all(x >= 0 and y >= 0 and (not i or x <= alpha*y)
                for i, x, y in zip(s, loss, e)), "envelope")
    require(mean(p, [i*y for i, y in zip(s, e)]) <= mean(p, s), "e-budget")
    return mean(p, [i*x for i, x in zip(s, loss)])/mean(p, s)


def safe_bound(plugin, q, delta, c, B=1, latent=False):
    """delta is conditional on acceptance, or use marginal delta/selection mass."""
    require(plugin >= 0 and B >= 0 and 0 < c <= 1 and 0 < q <= 1
            and 0 <= delta <= 1, "parameters")
    return F(plugin)/q + F(B)*delta/(1 if latent else c)


def audit_ipcw(rows, c, q, delta, B=1, latent=False):
    """Rows (mass, latent cell, selected, loss, T, C, G, H). Oracle audit only."""
    p = [r[0] for r in rows]
    law(p)
    groups = {}
    mass = truth = plugin = known = bad = F(0)
    for w, z, s, loss, t, censor, g, h in rows:
        require(s in (0, 1) and 0 <= loss <= B, "loss or selection")
        require(0 < c <= g <= 1 and 0 < h <= 1, "positivity")
        d = int(t <= censor)
        fail = g < q*h
        cell = (s, loss, t, g, fail if latent else None)
        old, residual = groups.get(z, (cell, F(0)))
        require(cell == old, "latent measurability")
        groups[z] = (old, residual+w*(d-g))
        mass += w*s
        truth += w*s*loss
        plugin += F(w)*s*d*loss/h
        known += F(w)*s*d*loss/g
        bad += w*s*fail
    require(all(r == 0 for _, r in groups.values()), "coarsening")
    require(mass > 0 and bad <= mass*delta, "failure budget")
    ub = safe_bound(plugin/mass, q, delta, c, B, latent)
    require(known == truth and truth <= mass*ub, "certificate")
    return truth/mass, plugin/mass, ub


def km_left(observed, t):
    """Reverse Kaplan-Meier at t-, removing event ties before censoring ties."""
    require(bool(observed) and all(d in (0, 1) for _, d in observed), "KM sample")
    g = F(1)
    for u in sorted({v for v, d in observed if not d and v < t}):
        risk = sum(v > u or (v == u and not d) for v, d in observed)
        g *= 1-F(sum(v == u and not d for v, d in observed), risk)
    return g


def pilot_ratio(counts, delta):
    """Simultaneous one-sided Chebyshev via variance <= 1/(4n), union bound.
    Only for independent Bernoulli observation in each fixed stratum.
    counts contains (observed, total). Returns zero if inconclusive.
    """
    require(0 < delta < 1 and bool(counts), "pilot")
    q = F(1)
    for k, n in counts:
        require(0 <= k <= n and n > 0, "counts")
        v = F(len(counts)*n, 4)/delta
        radius = isqrt(v.numerator//v.denominator)+1
        q = min(q, F(max(0, k-radius), k) if k else F(0))
    return q


def choose_lower(sample, levels, alpha, q=1, delta=0, floor=None):
    """Selected calibration triples (observed time, event, H).
    floor=None treats censored patients as event-free. Level zero is safe for T>=0.
    """
    require(0 <= delta < alpha < 1 and 0 <= q <= 1, "target")
    require(all(t >= 0 and d in (0, 1) and 0 < h <= 1 for t, d, h in sample), "sample")
    if floor is not None:
        require(0 < floor <= 1 and all(h >= floor for _, _, h in sample), "floor")
    cap = F(1)/floor if floor is not None else F(1)
    budget = (len(sample)+1)*q*(alpha-delta)
    def cost(b):
        return sum(F(1)/h if floor is not None else F(1)
                   for t, d, h in sample if d and t < b)
    return max([0]+[b for b in levels if b > 0 and cost(b)+cap <= budget])


def anytime(tree, alpha):
    """Node (capital, stop, [(branch_probability, child), ...]).
    Validate every edge budget, return stopped mean and alert probability.
    """
    require(0 < alpha < 1 and tree[0] <= 1, "root")
    def visit(node):
        k, stop, edges = node
        require(k >= 0 and isinstance(stop, bool), "node")
        if edges:
            p, nodes = zip(*edges)
            require(mean(p, [child[0] for child in nodes]) <= k, "drift")
            children = [visit(child) for child in nodes]
            if not stop:
                return tuple(mean(p, xs) for xs in zip(*children))
        return k, F(int(alpha*k >= 1))
    return visit(tree)
