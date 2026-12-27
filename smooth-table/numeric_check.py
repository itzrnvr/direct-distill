"""Floating-point companion to SmoothTable.lean (not part of the proof).
  python numeric_check.py          witness numbers + random checks of the general statements"""
import numpy as np
rng = np.random.default_rng(0)
sq = lambda A: float((A ** 2).sum())

def rrr(Y, F, r):                       # best rank-<=r M for ||Y - M F||^2, one eigendecomposition
    R = np.linalg.lstsq(F.T, Y.T, rcond=1e-11)[0].T
    v = np.linalg.eigh(R @ F @ Y.T)[1][:, ::-1][:, :r]
    return v @ v.T @ R
proj = lambda H: H.T @ np.linalg.inv(H @ H.T) @ H
means = lambda A, H: A @ H.T @ np.linalg.inv(H @ H.T)
def lift(X):                            # x1..xn, then x_i x_j for i<=j
    n = len(X); return np.vstack([X] + [X[i] * X[j] for i in range(n) for j in range(i, n)])

def fit(X, Y, H, r, lam):
    Q = np.eye(X.shape[1]) - proj(H); L = rrr(Y @ Q, X @ Q, r); R = Y - L @ X
    T, Z = means(R, H), lift(X); C = means(Z, H); W, s = [], []
    for j in range(len(H)):
        Rc, Zc = (R - T[:, [j]]) * H[j], (Z - C[:, [j]]) * H[j]; p = len(Z)
        Wj = rrr(np.hstack([Rc, np.zeros((len(Y), p))]), np.hstack([Zc, np.sqrt(lam) * np.eye(p)]), 1)
        W.append(Wj); s.append(sq(Rc - Wj @ Zc) / H[j].sum())
    return dict(L=L, T=T, C=C, W=W, s=np.array(s))

def weights(a, P, K, R, eps):
    d = np.linalg.norm(P - a[:, None], axis=0); cut = min(np.sort(d)[K], R)
    b = np.maximum(0, 1 - d / cut) ** 2; return b / (eps + b.sum())
def readout(m, x, K, R, eps, eta, rho, gated=True, cap=True):
    z = lift(x[:, None])[:, 0]; w = weights(z, m["C"], K, R, eps)
    rh = np.stack([m["T"][:, j] + m["W"][j] @ (z - m["C"][:, j]) for j in range(len(w))], 1)
    mu = rh @ w; V = float(w @ ((rh - mu[:, None]) ** 2).sum(0)); a = sq(mu) / (sq(mu) + V + w @ m["s"] + eta)
    D = (a if gated else 1) * mu
    return D * rho / np.sqrt(sq(D) + rho ** 2) if cap else D

if __name__ == "__main__":
    X = np.array([[3,-3,0,0,0,0,1,1,-1],[0,0,1,-1,3,-3,0,0,0]], float)
    Y = np.array([[6,-6,0,0,0,0,2,2,-2],[9,9,1,1,9,9,21,1,1]], float)
    H = np.eye(4)[:, [0,0,1,1,1,1,2,2,3]]
    m = fit(X, Y, H, 1, 1.0); Q = np.eye(9) - proj(H); Ls = rrr(Y, X, 1)
    print("L* =", m["L"].round(6).tolist(), " T* =", m["T"].round(6).tolist())
    print("slopes", [w.round(4).tolist()[1] for w in m["W"]], "var", m["s"].round(5))
    print("train: decoupled", round(sq((Y - m["L"] @ X) @ Q), 4), " sequential", round(sq((Y - Ls @ X) @ Q), 4), "L_seq", Ls.round(4).tolist())
    U = np.array([[1,1,1,1,-1,3,-3,0,0],[0,0,0,0,0,0,0,5/3,-5/3]], float)
    G = np.array([[2,2,2,2,-2,6,-6,0,0],[21,1,1,1,1,9,9,25/9,25/9]], float)
    par = dict(K=2, R=3.5, eps=1e-4, eta=1e-4, rho=100.0)
    def e(f, cols=range(9)): return round(sum(sq(G[:, i] - m["L"] @ U[:, i] - f(U[:, i])) for i in cols), 4)
    F = np.vstack([np.ones(9), lift(U)]); Ft = np.vstack([np.ones(9), lift(X)])
    print("held-out: gated", e(lambda x: readout(m, x, **par)), " un-gated", e(lambda x: readout(m, x, gated=False, **par)),
          " un-gated uncapped", e(lambda x: readout(m, x, gated=False, cap=False, **par)), " core only", e(lambda x: 0))
    print("  spike bucket: gated", e(lambda x: readout(m, x, **par), range(4)), " un-gated", e(lambda x: readout(m, x, gated=False, **par), range(4)))
    print("  lifted linear: fitted on train", round(sq(G - rrr(Y, Ft, 2) @ F), 4), " best possible, fitted on the held-out set", round(sq(G - rrr(G, F, 2) @ F), 4))
    print("  outputs", [readout(m, U[:, i], **par)[1].round(4) for i in range(9)])

    bad = win = 0; gap = []
    for _ in range(400):                # decoupled <= sequential; any other rank-r core is no better
        n, d, N, B, r = 4, 3, 24, 6, int(rng.integers(1, 3)); lab = np.r_[np.arange(B), rng.integers(0, B, N - B)]
        H = np.eye(B)[:, lab]; X = rng.normal(size=(n, N)); Y = rng.normal(size=(d, n)) @ X + rng.normal(size=(d, B)) * 6 @ H + .3 * rng.normal(size=(d, N))
        Q = np.eye(N) - proj(H); E = lambda L: sq((Y - L @ X) @ Q); a, b = E(rrr(Y @ Q, X @ Q, r)), E(rrr(Y, X, r))
        bad += a > b + 1e-9; win += a < b - 1e-9; gap.append(a / b)
    print(f"random A: violations {bad}/400, strict {win}/400, median error ratio {np.median(gap):.3f}")
    d, n, T = 3, 4, 400000; mean = np.array([1., -.5, .3]); s = 1.5   # risk formula, iid Gaussian
    t = mean + s * rng.normal(size=(T, n, d)).mean(1); q = mean + s * rng.normal(size=(T, d)); v = d * s * s
    for a in (0, .3, sq(mean) / (sq(mean) + v / n), 1): print(f"risk alpha={a:.3f}: sampled {((q - a * t) ** 2).sum(1).mean():.3f}  formula {(1-a)**2*sq(mean) + a*a*v/n + v:.3f}")
