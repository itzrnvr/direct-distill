"""Independent numerical verification for projected-quad-address."""
import math
import itertools
import numpy as np


def phi2(x: np.ndarray) -> np.ndarray:
    d = x.shape[0]
    feats = list(x)
    for i in range(d):
        for j in range(i, d):
            feats.append(x[i] * x[j])
    return np.asarray(feats, dtype=np.float64)


def coeff_of_symm(Q: np.ndarray) -> np.ndarray:
    k = Q.shape[0]
    coeffs = [0.0] * k
    for i in range(k):
        for j in range(i, k):
            coeffs.append(Q[i, j] if i == j else 2.0 * Q[i, j])
    return np.asarray(coeffs, dtype=np.float64)


def check_dimensions():
    for d in [1, 2, 4, 8, 16, 64, 1024]:
        dim = d + d * (d + 1) // 2
        assert 2 * dim == d * (d + 3)
    assert (1024 + 1024 * 1025 // 2) == 525824
    assert (64 + 64 * 65 // 2) == 2144
    print("OK dimensions: d=1024 -> 525824, k=64 -> 2144 (245.3x reduction)")


def check_phi2_and_sandwich():
    rng = np.random.default_rng(42)
    for trial in range(25):
        d, k, m = 6, 3, 4
        Qs = []
        for _ in range(m):
            A = rng.normal(size=(d, d))
            Qs.append(0.5 * (A + A.T))
        M_Q = sum(Q @ Q for Q in Qs)
        evals, evecs = np.linalg.eigh(M_Q)
        order = np.argsort(evals)[::-1]
        evals, evecs = evals[order], evecs[:, order]
        P = evecs[:, :k].T
        assert np.allclose(P @ P.T, np.eye(k), atol=1e-12)
        Pi = P.T @ P
        tail = float(np.sum(evals[k:]))

        lhs_sum = 0.0
        for Q in Qs:
            tr_q = float(np.trace((np.eye(d) - Pi) @ (Q @ Q)))
            frob_err = float(np.sum((Q - Pi @ Q @ Pi) ** 2))
            assert tr_q - 1e-10 <= frob_err <= 2.0 * tr_q + 1e-10
            lhs_sum += frob_err
            x = rng.normal(size=d)
            exact = float(x @ Q @ x)
            approx = float(coeff_of_symm(P @ Q @ P.T) @ phi2(P @ x))
            assert math.isclose(approx, float(x @ (Pi @ Q @ Pi) @ x), abs_tol=1e-10)
        assert lhs_sum <= 2.0 * tail + 1e-10

        # Pointwise bound check
        x = rng.normal(size=d)
        sq_err = sum(
            (float(x @ Q @ x) - float(coeff_of_symm(P @ Q @ P.T) @ phi2(P @ x))) ** 2
            for Q in Qs
        )
        assert sq_err <= 2.0 * (float(np.sum(x ** 2)) ** 2) * tail + 1e-10

        # Single symmetric Q sorted by |lambda_i| (including +/- lambda degeneracy)
        Q0 = np.diag([3.0, -3.0, 2.0, -1.0, 0.5, 0.0])
        ev0, ec0 = np.linalg.eigh(Q0)
        ord0 = np.argsort(-(ev0 ** 2))
        P0 = ec0[:, ord0[:2]].T
        Pi0 = P0.T @ P0
        assert math.isclose(float(np.sum((Q0 - Pi0 @ Q0 @ Pi0) ** 2)), float(np.sum(ev0[ord0[2:]] ** 2)), abs_tol=1e-12)
    print("OK phi2 recovery, two-sided sandwich, and +/-lambda single-Q optimality (25 trials)")


def check_k3_recovery_and_witnesses():
    # Exact 3-point kurtosis-3 recovery with anisotropic scale s = [10, 10, 1, 1]
    vals = np.array([-math.sqrt(3.0), 0.0, math.sqrt(3.0)])
    probs = np.array([1.0 / 6.0, 2.0 / 3.0, 1.0 / 6.0])
    s = np.array([10.0, 10.0, 1.0, 1.0])
    Q = np.diag([0.0, 0.0, 1.0, 2.0])
    l = np.array([0.7, -1.3, 0.5, 2.1])
    c = 3.5

    H = np.zeros((4, 4))
    lin = np.zeros(4)
    Sigma = np.diag(s ** 2)
    for idx in itertools.product(range(3), repeat=4):
        w = probs[idx[0]] * probs[idx[1]] * probs[idx[2]] * probs[idx[3]]
        u = np.array([vals[i] for i in idx])
        x = s * u
        y = c + float(l @ x) + float(x @ Q @ x)
        H += w * y * (np.outer(x, x) - Sigma)
        lin += w * float(u @ Q @ u) * u
    Sinv = np.diag(1.0 / (s ** 2))
    assert np.allclose(lin, 0.0, atol=1e-12)
    assert np.allclose(Sinv @ H @ Sinv, 2.0 * Q, atol=1e-11)

    # Witness 1: PCA picks e0, e1 (err=5); M_Q picks e2, e3 (err=0)
    P_pca = np.array([[1, 0, 0, 0], [0, 1, 0, 0]], dtype=float)
    P_opt = np.array([[0, 0, 1, 0], [0, 0, 0, 1]], dtype=float)
    assert math.isclose(np.sum((Q - P_pca.T @ P_pca @ Q @ P_pca.T @ P_pca) ** 2), 5.0, abs_tol=1e-12)
    assert math.isclose(np.sum((Q - P_opt.T @ P_opt @ Q @ P_opt.T @ P_opt) ** 2), 0.0, abs_tol=1e-12)

    # Witness 2: Q = diag(3, 2, 1), k = 1 -> 5 <= 5 <= 10
    Q2 = np.diag([3.0, 2.0, 1.0])
    P2 = np.array([[1.0, 0.0, 0.0]])
    Pi2 = P2.T @ P2
    tr2 = float(np.trace((np.eye(3) - Pi2) @ (Q2 @ Q2)))
    fr2 = float(np.sum((Q2 - Pi2 @ Q2 @ Pi2) ** 2))
    assert math.isclose(tr2, 5.0) and math.isclose(fr2, 5.0)
    print("OK k3 exact dxd recovery + Witness 1 (PCA=5, opt=0, dim 5<14) + Witness 2 (5<=5<=10)")


if __name__ == "__main__":
    check_dimensions()
    check_phi2_and_sandwich()
    check_k3_recovery_and_witnesses()
