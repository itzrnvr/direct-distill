"""Small-sample Kronecker curvature. NumPy only, with no dense curvature matrix.

The returned factors describe the *unregularized* truncation B. The estimate
is alpha B + gamma I. Indices use row-major order, so U ⊗ V acts as U W Vᵀ.
"""

from dataclasses import dataclass
from numbers import Integral
import numpy as np


def _samples(x, name):
    if np.iscomplexobj(x):
        raise ValueError(f"{name} must be real")
    x = np.asarray(x, dtype=np.float64)
    if x.ndim != 3 or x.shape[0] == 0 or x.shape[1] == 0 or x.shape[1] != x.shape[2]:
        raise ValueError(f"{name} must contain one or more square matrices")
    if not np.isfinite(x).all():
        raise ValueError(f"{name} must be finite")
    t = x.swapaxes(1, 2)
    # Allow roundoff in PSD data such as outer products. Project away skew noise.
    scale = np.max(np.abs(x), axis=(1, 2))
    tol = 32 * x.shape[1] * np.finfo(float).eps * scale
    if np.any(np.max(np.abs(x - t), axis=(1, 2)) > tol):
        raise ValueError(f"{name} must be symmetric")
    x = 0.5 * x + 0.5 * t
    if np.any(np.linalg.eigvalsh(x)[:, 0] < -tol):
        raise ValueError(f"{name} must be positive semidefinite")
    return x


def _features(samples):
    """Columns are the mean and the N scaled deviations in symmetric coordinates."""
    n, d, _ = samples.shape
    i, j = np.triu_indices(d)
    coords = samples[:, i, j].T
    # Each off-diagonal value occurs twice in the Frobenius inner product.
    coords[i != j] *= np.sqrt(2.0)
    mean = coords.mean(axis=1, keepdims=True)
    return np.concatenate((mean, (coords - mean) / np.sqrt(n)), axis=1)


def _unpack(columns, d, q):
    """Undo the isometric symmetric packing, padding missing terms with zeros."""
    i, j = np.triu_indices(d)
    values = columns.T.copy()
    values[:, i != j] /= np.sqrt(2.0)
    out = np.zeros((q, d, d))
    out[:len(values), i, j] = values
    out[:len(values), j, i] = values
    return out


@dataclass(frozen=True)
class Estimate:
    left: np.ndarray
    right: np.ndarray
    alpha: float
    gamma: float
    floor: float
    upper: float
    kept: float
    tail: float

    def raw_action(self, w):
        """Apply B without assembling B or the rearranged sample matrix."""
        if np.iscomplexobj(w):
            raise ValueError("W must be real")
        w = np.asarray(w, dtype=np.float64)
        if w.shape != (self.left.shape[1], self.right.shape[1]):
            raise ValueError("W has incompatible dimensions")
        out = np.zeros_like(w)
        for u, v in zip(self.left, self.right):
            out += (u @ w) @ v.T
        return out

    def apply(self, w):
        """Apply the positive definite estimate."""
        return self.alpha * self.raw_action(w) + self.gamma * np.asarray(w, dtype=np.float64)


def fit(G, A, q=2, *, prior=0.25, condition_limit=9.0):
    """Fit q stored Kronecker terms and one scalar shift.

    G and A contain paired samples, with shapes (N,m,m) and (N,n,n).
    prior is the positive isotropic scale s. The condition number bound
    is an exact-arithmetic statement. Choose scales away from overflow
    and underflow when evaluating with floating point.
    """
    G = _samples(G, "G")
    A = _samples(A, "A")
    N, m, _ = G.shape
    n = A.shape[1]
    if A.shape[0] != N:
        raise ValueError("G and A must have the same number of samples")
    if isinstance(q, bool) or not isinstance(q, Integral) or not 0 < q < min(m*m, n*n):
        raise ValueError("q must be an integer with 0 < q < min(m², n²)")
    if not np.isfinite(prior) or prior <= 0:
        raise ValueError("prior must be positive and finite")
    if not np.isfinite(condition_limit) or condition_limit <= 1:
        raise ValueError("condition_limit must be finite and greater than one")

    # QR retains the nonzero singular values of X Yᵀ in the smaller
    # R_X R_Yᵀ. Its two dimensions are at most N+1, even for very large m,n.
    qx, rx = np.linalg.qr(_features(G), mode="reduced")
    qy, ry = np.linalg.qr(_features(A), mode="reduced")
    u, sigma, vt = np.linalg.svd(rx @ ry.T, full_matrices=False)
    k = min(q, len(sigma))
    root = np.sqrt(sigma[:k])
    left = _unpack((qx @ u[:, :k]) * root, m, q)
    right = _unpack((qy @ vt[:k].T) * root, n, q)
    kept = float(np.hypot.reduce(sigma[:k], initial=0.0))
    tail = float(np.hypot.reduce(sigma[k:], initial=0.0))
    alpha = N / (N + 1)
    floor = max(prior / (N + 1), alpha * (kept + tail) / (condition_limit - 1))
    gamma = floor + alpha * tail
    upper = gamma + alpha * kept
    if not 0.0 < floor <= upper < np.inf:
        raise ArithmeticError("rescale the input or regularization parameters")
    return Estimate(left, right, alpha, gamma, floor, upper, kept, tail)


if __name__ == "__main__":
    samples = np.array([np.diag([1., 0.]), np.full((2, 2), 0.5)])
    mean = samples.mean(axis=0)
    for budget in (1, 2):
        result = fit(samples, samples, q=budget)
        err_est = err_sep = 0.
        for i, j in np.ndindex(2, 2):
            w = np.zeros((2, 2))
            w[i, j] = 1.
            true_w = sum(g @ w @ g.T for g in samples) / 2
            err_est += np.sum((true_w - result.apply(w)) ** 2)
            err_sep += np.sum((true_w - mean @ w @ mean.T) ** 2)
        print(f"q={budget}  tail={result.tail:.9g}  shift={result.gamma:.9g}  "
              f"squared errors  estimate={err_est:.9g}  separate={err_sep:.9g}")
