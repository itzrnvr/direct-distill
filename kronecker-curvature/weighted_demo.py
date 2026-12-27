"""Matrix-free square-root action for the optional weighted-SVD comparison.

This evaluates a diagnostic on an already fitted positive definite operator.
The estimator itself is the closed form in estimator.py.
"""

from dataclasses import dataclass
from numbers import Integral
import numpy as np

from estimator import Estimate, fit


@dataclass(frozen=True)
class WeightedAction:
    matrix: np.ndarray
    remainder_bound: float
    terms: int


def weighted_action(est: Estimate, w, *, tolerance=1e-10, max_terms=4096):
    """Approximate reshape(sqrt(est) vec(w)) by a convergent binomial series.

    The returned bound is absolute in Frobenius norm for exact arithmetic.
    It bounds the series remainder and does not include floating-point roundoff.
    """
    if np.iscomplexobj(w):
        raise ValueError("W must be real")
    w = np.asarray(w, dtype=np.float64)
    if w.shape != (est.left.shape[1], est.right.shape[1]) or not np.isfinite(w).all():
        raise ValueError("W must be a finite matrix of the fitted shape")
    if not np.isfinite(tolerance) or tolerance <= 0:
        raise ValueError("tolerance must be finite and positive")
    if isinstance(max_terms, bool) or not isinstance(max_terms, Integral) or max_terms < 0:
        raise ValueError("max_terms must be a nonnegative integer")
    root = np.sqrt(est.upper)
    ratio = est.floor / est.upper
    if not 0.0 < ratio <= 1.0:
        raise ArithmeticError("the spectral window must be positive and finite")
    z = 1.0 - ratio
    # sqrt(1-x) = 1 - sum a_k x^k. The a_k are positive and decreasing.
    power = w
    total = w.copy()
    weight = 0.5
    z_power = z
    scale = root * float(np.linalg.norm(w)) / ratio
    for k in range(max_terms + 1):
        bound = scale * weight * z_power
        if bound <= tolerance:
            return WeightedAction(root * total, float(bound), k)
        if k == max_terms:
            break
        power = power - est.apply(power) / est.upper
        total -= weight * power
        # After including a_(k+1), prepare the first omitted coefficient.
        weight *= (2 * k + 1) / (2 * k + 4)
        z_power *= z
    raise ArithmeticError(f"series remainder bound {bound:.3g} exceeds the requested tolerance")


def reversal():
    """Two diagonal sample pairs. Reference and baseline actions are analytic."""
    first, second = np.diag([1., 0.]), np.diag([0., 1.])
    g = np.array([1.5 * first, 0.5 * second])
    a = np.array([first, second])
    w = np.diag([1., 8. / 5.])
    model = fit(g, a, q=2)
    z_true = np.sqrt(np.array([[0.75, 0.], [0., 0.25]])) * w
    z_sep = np.sqrt(np.array([[0.375, 0.375], [0.125, 0.125]])) * w
    z_fit = weighted_action(model, w, tolerance=1e-12)
    return z_true, z_sep, z_fit


if __name__ == "__main__":
    truth, sep, est = reversal()
    for name, z in (("Population", truth), ("Separable", sep), ("Two terms + shift", est.matrix)):
        scores = np.diag(z @ z.T)
        u, _, _ = np.linalg.svd(z, full_matrices=False)
        print(f"{name:20s} squared row lengths {scores}   leading axis {1 + np.argmax(abs(u[:,0]))}")
    print(f"Series terms {est.terms}   remainder bound {est.remainder_bound:.3g}")
