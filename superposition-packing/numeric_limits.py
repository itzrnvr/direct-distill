"""Floating-point sanity checks of the limit theorems in Superposition.lean (not part of the proof)."""
import itertools, math
import numpy as np
rng = np.random.default_rng(1)
def coh(P):
    G = np.abs(P.T @ P); np.fill_diagonal(G, 0); return G.max()
def decode(P, y, s, tau, kappa=0.0):
    """peeling with stopping threshold; every fitted coefficient and response is perturbed within kappa"""
    N = P.shape[1]; S = []; u = np.zeros(N)
    for _ in range(s):
        v = P.T @ (y - P @ u) + rng.uniform(-kappa, kappa, N)
        v[S] = 0; j = int(np.abs(v).argmax())
        if abs(v[j]) <= tau: break
        S.append(j); u = np.zeros(N)
        G = P[:, S].T @ P[:, S]; u[S] = np.linalg.solve(G, P[:, S].T @ y + rng.uniform(-kappa, kappa, len(S)))
    return u, S
# frame of size q^2 x q^3 with entries +-1/q from GF(2^m)
def bent(m):
    q = 2**m; poly = {2: 0b111, 3: 0b1011}[m]
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            a <<= 1
            if a & q: a ^= poly
            b >>= 1
        return r
    lam = lambda t: 1 - 2*(t & 1)   # nonzero linear functional
    F = np.zeros((q*q, q**3))
    for (x, y), (a, u, v) in itertools.product(itertools.product(range(q), repeat=2), itertools.product(range(q), repeat=3)):
        F[x*q + y, (a*q + u)*q + v] = lam(mul(a, mul(x, y)) ^ mul(u, x) ^ mul(v, y))/q
    return F
for m in (2, 3):
    F = bent(m); q = 2**m
    print(f"bent frame q={q}: {F.shape}, unit {np.allclose((F**2).sum(0), 1)}, coherence {coh(F):.4f} = 1/q {1/q:.4f}")
s, mu = 4, coh(F); B = 1 - (2*s - 1)*mu; worst = 0; false = 0; missed = 0
for _ in range(400):
    z = np.zeros(F.shape[1]); I = rng.choice(len(z), s, False); z[I] = rng.choice([1, -1], s)*10**rng.uniform(-2, 3, s)
    e = rng.normal(size=F.shape[0])*10**rng.uniform(-6, -1); eps = np.abs(F.T @ e).max(); k = eps*rng.uniform(0, 1)
    u, S = decode(F, F @ z + e, s, (1 + mu)*(eps + k)/B, k)
    worst = max(worst, np.abs(u - z).max()/(2*(eps + k)/B)); false += len(set(S) - set(I)); missed += sum(abs(z[i]) > 2*(eps + k)/B and i not in S for i in I)
print(f"noise: worst error / bound {worst:.3f}, false atoms {false}, atoms above the bound missed {missed}")
for s, mu in ((2, .2), (3, .15)):
    n = 2*s; B = 1 - (2*s - 1)*mu; P = math.sqrt(1 + mu)*np.eye(n) + (math.sqrt(B) - math.sqrt(1 + mu))/n
    h = 2/B; one = np.ones(n); z = np.r_[h*np.ones(s), np.zeros(s)]; w = z - h*one
    print(f"noise lower bound s={s}: coherence {coh(P):.3f}, same y {np.allclose(P@z - h/2*P@one, P@w + h/2*P@one)}, noise {np.abs(P.T@P@one*h/2).max():.3f}, distance {np.abs(z-w).max():.3f} = 2/B {2/B:.3f}")
K, m, n = 3, 2, 2; W = rng.normal(size=(K, m, n)); W /= np.sqrt((W**2).sum((1, 2)))[:, None, None]; err = 0
for c in itertools.product([1, -1], repeat=K*n):
    C = np.array(c).reshape(K, n); S = sum(W[k]*C[k] for k in range(K)); err += ((S*C[0]/K - W[0])**2).sum()
print(f"dense, scaled readout: relative error {err/2**(K*n):.4f}, limit 1-1/K {1-1/K:.4f}")
A = rng.normal(size=(4, 12)); print("dense, best linear decoder of a random code: ", round(((np.eye(12) - np.linalg.pinv(A)@A)**2).sum()/12, 4), "limit", 1 - 4/12)
for s in (63, 64, 65): print(f"d=16384, s={s}: sufficient {2*s-1 < 128}, necessary {99*(2*s-1)**2 + 1 < 100*16384}")
d, N, s = 6, 40, 3; T = np.vander(np.linspace(-1, 1, N), d, increasing=True).T; T /= np.linalg.norm(T, axis=0)
sv = min(np.linalg.svd(T[:, list(c)], compute_uv=False)[-1] for c in (rng.choice(N, 2*s, False) for _ in range(3000)))
print(f"d=2s={d}, N={N}: smallest singular value over 3000 random 2s-column blocks {sv:.1e} (positive, but tiny: not noise-stable)")
