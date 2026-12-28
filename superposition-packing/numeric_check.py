"""Floating-point sanity checks of the claims proved in Superposition.lean (not part of the proof)."""
import itertools, math
import numpy as np

def coh(P):
    G = np.abs(P.T @ P); np.fill_diagonal(G, 0); return G.max()
def peel(P, y, T, trace=False):
    N = P.shape[1]; S = []; z = np.zeros(N); hist = []
    for _ in range(T):
        v = P.T @ (y - P @ z)
        if np.abs(v).max() < 1e-9: break
        S = sorted(set(S) | {i for i in range(N) if abs(v[i]) > np.abs(v).max() - 1e-9})
        z = np.zeros(N); z[S] = np.linalg.lstsq(P[:, S], y, rcond=None)[0]; hist.append((list(S), z.round(4)))
    return (z, hist) if trace else z
welch = lambda d, N: math.sqrt((N - d) / (d * (N - 1)))

r3, r5 = math.sqrt(3), math.sqrt(5)
merc = np.array([[1, -.5, -.5], [0, r3/2, -r3/2]])
b, a = -(1 + r5)/8, r5/2
simp = np.hstack([a*np.eye(4) + b, np.full((4, 1), .5)])
g = (1 + r5)/2; c = 1/math.sqrt(g + 2)
ico = c*np.array([[0,0,1,1,g,-g],[1,1,g,-g,0,0],[g,-g,0,0,1,1]])
for n, P in [("mercedes 2x3", merc), ("simplex 4x5", simp), ("icosahedral 3x6", ico)]:
    print(f"{n}: norms ok {np.allclose((P**2).sum(0),1)}, coherence {coh(P):.6f}, Welch {welch(*P.shape):.6f}")

z = np.array([10, 1, 0, 0, 0.]); y = simp @ z
print("drowned tail, one-step proxies:", (simp.T @ y).round(4)); print("  peel:", peel(simp, y, 2, True)[1])
z = np.array([10, 1, 0, 0, 0, 0.]); print("icosahedral 10:1 peel:", peel(ico, ico @ z, 2, True)[1])

u = np.array([1, .9, 0]); w = np.array([.1, 0, -.9])
print("stated dominance condition is ambiguous: same y?", np.allclose(merc @ u, merc @ w), " peel gives", peel(merc, merc @ u, 2).round(4))
e = np.full(36, 1/6); e[0] = -1/6; F = np.hstack([np.eye(36), e[:, None]])
z = np.zeros(37); z[[0, 1, 36]] = 1, .95, .9
print("order claim: coherence", coh(F).round(4), "(2s-1)mu =", (5*coh(F)).round(4), "first pick:", peel(F, F @ z, 1, True)[1][0][0], "largest entry: 0")

# literal iterated thresholding (no refit) on the drowned-tail instance
z = np.array([10, 1, 0, 0, 0.]); y = simp @ z; x = np.zeros(5)
for t, tau in enumerate([5, .5, .5, .5, .5, .5]):
    v = x + simp.T @ (y - simp @ x); x = np.where(np.abs(v) > tau, v, 0); print("  literal iteration", t+1, "error", np.abs(x - z).max())

# Rademacher law, all sign assignments
W = np.array([[[1, 2], [3, 4]], [[5, 6], [7, 8.]]]); x = np.array([1, 1.]); outs = []
for s in itertools.product([1, -1], repeat=4):
    C = np.array(s).reshape(2, 2); S = sum(W[k]*C[k] for k in range(2)); outs.append(S @ (C[0]*x))
outs = np.array(outs); print("mean", outs.mean(0), "W1x", W[0] @ x, "variance", ((outs - W[0] @ x)**2).sum(1).mean(), "law", ((W[1]**2).sum(0)*x**2).sum())

# polynomial frame, p = 7, r = 2
p = 7; fs = list(itertools.product(range(p), repeat=3)); D = np.zeros((p*p, len(fs)))
for j, f in enumerate(fs):
    for t in range(p): D[t*p + (f[0] + f[1]*t + f[2]*t*t) % p, j] = 1/math.sqrt(p)
print(f"polynomial frame p=7: d={p*p}, N={len(fs)}, coherence {coh(D):.4f} vs 2/p={2/p:.4f}, Welch {welch(p*p,len(fs)):.4f}")
rng = np.random.default_rng(0); ok = True
D11 = None
s = 2  # (2s-1)*2 = 6 < 7
for _ in range(300):
    z = np.zeros(len(fs)); z[rng.choice(len(fs), s, False)] = rng.choice([1, -1], s)*10**rng.uniform(-4, 4, s)
    ok &= np.allclose(peel(D, D @ z, s), z, rtol=1e-6, atol=1e-7)
print("  random 2-sparse, 10^8 dynamic range, all recovered:", ok)
for s in (1, 2, 5, 25, 51, 52):
    A = (2*s - 1)**2; print(f"s={s}: Welch-necessary d for N>=100d: {99*A//100 + 1 if s > 1 else 2}")
