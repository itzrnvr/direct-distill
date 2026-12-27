"""Floating-point companion to JointLowRank.lean (not part of the proof).
  python numeric_check.py 0|1|2   random teachers, unit scales exp(d*N(0,1)); compares solver / baseline
  python numeric_check.py bound   compressible teachers: all-scale bound vs Taylor bound vs true error
The gradient-based optimiser is only a yardstick; the solver itself never uses it."""
import sys
import numpy as np
F = np.linalg.norm
g = lambda t: t / np.sqrt(1 + t * t)
feat = lambda U, V, X: g(U @ X) * (V @ X)
def eig(K):
    w, v = np.linalg.eigh((K + K.T) / 2); return w[::-1], v[:, ::-1]
def top_pinv(K, r):
    w, v = eig(K); w, v = w[:r], v[:, :r]; k = w > 1e-12 * max(w[0], 1e-300)
    return (v[:, k] / w[k]) @ v[:, k].T
tail = lambda K, r: max(eig(K)[0][r:].sum(), 0)
row_trunc = lambda A, X, M, r: A @ X @ top_pinv(X.T @ M @ X, r) @ X.T @ M
def refit(Y, P, r):
    R = np.linalg.lstsq(P.T, Y.T, rcond=1e-11)[0].T; _, v = eig(R @ P @ Y.T); return v[:, :r] @ v[:, :r].T @ R
def err(Y, t, X): return ((Y - t[2] @ feat(t[0], t[1], X)) ** 2).sum()
def with_refit(U, V, X, Y, r): return U, V, refit(Y, feat(U, V, X), r)
def seq(U, V, W, X, Y, r): return with_refit(row_trunc(U, X, U.T @ U, r), row_trunc(V, X, V.T @ V, r), X, Y, r)
def tensor(U, V, W, X, Y, r):
    S = X @ X.T; WW = W.T @ W
    return with_refit(row_trunc(U, X, U.T @ (WW * (V @ S @ V.T)) @ U, r), row_trunc(V, X, V.T @ (WW * (U @ S @ U.T)) @ V, r), X, Y, r)
def unit(U, V, W, X, Y, r):
    infl = np.abs(W.T @ W).sum(1); a = U @ X
    MV = V.T @ np.diag(infl * (g(a) ** 2).max(1)) @ V; Vt = row_trunc(V, X, MV, r)
    MU = U.T @ np.diag(infl * ((np.minimum(1, 2 / np.sqrt(1 + a * a)) * (Vt @ X)) ** 2).max(1)) @ U
    excess = (np.sqrt(tail(X.T @ MU @ X, r)) + np.sqrt(tail(X.T @ MV @ X, r))) ** 2
    return with_refit(row_trunc(U, X, MU, r), Vt, X, Y, r), excess
def polish(t, X, Y, r):
    U, V, W = t; G = g(U @ X); n = len(X)
    q = np.linalg.svd(V, full_matrices=False); L = q[0][:, :r] * q[1][:r]
    A = np.einsum('ais,qi->aisq', np.einsum('ak,ki,ks->ais', W, G, L), X).reshape(Y.size, -1)
    V = V + L @ np.linalg.lstsq(A, (Y - W @ (G * (V @ X))).ravel(), rcond=1e-11)[0].reshape(r, n)
    B = np.linalg.svd(V, full_matrices=False)[2][:r]
    A = np.einsum('ak,ki,si->aiks', W, G, B @ X).reshape(Y.size, -1)
    V = V + np.linalg.lstsq(A, (Y - W @ (G * (V @ X))).ravel(), rcond=1e-11)[0].reshape(len(U), -1) @ B
    return with_refit(U, V, X, Y, r)
def floor(Y, r): return (np.linalg.svd(Y, compute_uv=False)[r:] ** 2).sum()
def reference(Y, X, starts, m, n, r):
    from scipy.optimize import minimize
    shapes = ((m, r), (r, n), (m, r), (r, n), (n, r), (r, m))
    def f(z):
        P = []; i = 0
        for s in shapes: P.append(z[i:i + s[0] * s[1]].reshape(s)); i += s[0] * s[1]
        a, b, c, d, e, h = P; bX = b @ X; dX = d @ X; S = a @ bX; G = g(S); T = c @ dX; hP = h @ (G * T)
        R = e @ hP - Y; eR = 2 * e.T @ R; Q = h.T @ eR; QG = Q * G; QT = Q * T * (1 + S * S) ** -1.5
        gr = (QT @ bX.T, a.T @ QT @ X.T, QG @ dX.T, c.T @ QG @ X.T, 2 * R @ hP.T, eR @ (G * T).T)
        return (R * R).sum(), np.concatenate([x.ravel() for x in gr])
    best = np.inf
    for t in starts:
        z = []
        for M in t:
            u, s, v = np.linalg.svd(M, full_matrices=False); q = np.sqrt(s[:r]); z += [(u[:, :r] * q).ravel(), (q[:, None] * v[:r]).ravel()]
        best = min(best, minimize(f, np.concatenate(z), jac=True, method='L-BFGS-B', options=dict(maxiter=300)).fun)
    return best
def compare(dec, T=80, m=12, n=8, N=120):
    rng = np.random.default_rng(7); d = lambda k: np.exp(dec * rng.normal(size=k))
    for s in (.05, 1., 20.):
        R = []
        for k in range(T):
            r = int(rng.integers(1, 5)); U = d(m)[:, None] * rng.normal(size=(m, n)); V = d(m)[:, None] * rng.normal(size=(m, n))
            W = rng.normal(size=(n, m)) * d(m); X = s * rng.normal(size=(n, N)); Y = W @ feat(U, V, X); a = (U, V, W, X, Y, r)
            b = seq(*a); J = tensor(*a); A, ex = unit(*a); c = [polish(t, X, Y, r) for t in (b, J, A)]; e = [err(Y, t, X) for t in c]
            t = c[int(np.argmin(e))]; Es, Ef = err(Y, b, X), min(e); Xt = s * rng.normal(size=(n, 1000)); Yt = W @ feat(U, V, Xt)
            assert err(Y, A, X) <= (floor(Y, r) + ex) * (1 + 1e-9)
            ro = reference(Y, X, [t, b, (rng.normal(size=U.shape) / s, rng.normal(size=V.shape), rng.normal(size=W.shape))], m, n, r) if k < 12 else np.nan
            R.append((err(Y, J, X) < Es, Ef < Es * (1 - 1e-9), Ef / Es, err(Yt, t, Xt) / err(Yt, b, Xt), Ef / floor(Y, r), Ef / min(ro, Ef) if ro == ro else np.nan))
        R = np.array(R, float); md = np.nanmedian
        print(f"spread {dec:g} scale {s:5g} | Part I wins {int(R[:,0].sum())}/{T} | solver wins {int(R[:,1].sum())}/{T}, E/E_seq median {md(R[:,2]):.3f} worst {R[:,2].max():.3f}"
              f" | held-out wins {int((R[:,3]<1).sum())}/{T}, median {md(R[:,3]):.3f} | E/floor median {md(R[:,4]):.2f} | E/reference median {md(R[:,5]):.2f} max {np.nanmax(R[:,5]):.2f}", flush=True)
def bound(T=40, m=12, n=8, N=120, r=3):
    rng = np.random.default_rng(3); lr = lambda a, b, d: rng.normal(size=(a, r)) @ rng.normal(size=(r, b)) / np.sqrt(r) + d * rng.normal(size=(a, b))
    for d in (0, .003, .03):
        for s in (.05, 1., 20., 1e3, 1e5):
            O = []
            for _ in range(T):
                U, V, W = lr(m, n, d), lr(m, n, d), lr(n, m, d); X = s * rng.normal(size=(n, N)); Y = W @ feat(U, V, X); y = (Y ** 2).sum()
                A, ex = unit(U, V, W, X, Y, r); O.append(((floor(Y, r) + ex) / y, (F(W) * F(U @ X) ** 3 * F(V @ X)) ** 2 / y, err(Y, A, X) / y))
            O = np.median(O, 0); print(f"noise {d:5g} scale {s:7g} | all-scale bound/|Y|^2 {O[0]:.2g} | Taylor remainder^2/|Y|^2 {O[1]:.2g} | true E/|Y|^2 {O[2]:.2g}", flush=True)
if __name__ == "__main__":
    bound() if sys.argv[1] == "bound" else compare(float(sys.argv[1]))
