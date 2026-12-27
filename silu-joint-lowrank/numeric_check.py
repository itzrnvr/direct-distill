"""Independent numerical verification for silu-joint-lowrank."""
import math
import numpy as np


def sigmoid(t):
    return 1.0 / (1.0 + np.exp(-np.clip(t, -500, 500)))


def silu(t):
    return t * sigmoid(t)


def silu_deriv(t):
    s = sigmoid(t)
    return s * (1.0 + t * (1.0 - s))


def check_silu_analysis():
    ts = np.linspace(-30.0, 30.0, 200001)
    d = silu_deriv(ts)
    assert np.max(np.abs(d)) <= 1.1
    assert np.allclose(silu_deriv(-ts), 1.0 - d, atol=1e-12)
    assert np.max(np.abs(silu(ts) - 0.5 * ts) - 0.25 * ts ** 2) <= 1e-12
    assert np.max(np.abs(silu(ts) - (0.5 * ts + 0.25 * ts ** 2)) - (ts ** 4) / 48.0) <= 1e-12

    # Global min bracket (-1.28, -1.20), silu(t*) > -0.28
    idx = int(np.argmin(silu(ts)))
    t_star = float(ts[idx])
    assert -1.28 < t_star < -1.20
    assert abs(t_star + 1.0 + math.exp(t_star)) < 1e-3
    assert silu(t_star) > -0.28

    # Non-saturation counterexample at (10, 11)
    lhs = (2.0 / math.sqrt(1.0 + 10.0 ** 2)) * abs(10.0 - 11.0)
    rhs = abs(float(silu(10.0) - silu(11.0)))
    assert lhs < rhs, f"Expected {lhs} < {rhs}"
    print(
        f"OK silu analysis: max|silu'|={np.max(np.abs(d)):.6f}<=1.1, "
        f"t*={t_star:.5f}, silu(t*)={float(silu(t_star)):.5f}>-0.28, "
        f"counterexample {lhs:.4f} < {rhs:.4f}"
    )


def check_tensor_and_perturbation():
    rng = np.random.default_rng(7)
    for scale in [0.05, 0.5, 2.0, 10.0]:
        n, m, N = 5, 6, 20
        U = rng.normal(size=(m, n)) * 0.5
        V = rng.normal(size=(m, n)) * 0.5
        W = rng.normal(size=(n, m)) * 0.5
        X = rng.normal(size=(n, N)) * scale
        Y = W @ (silu(U @ X) * (V @ X))
        T = 0.5 * W @ ((U @ X) * (V @ X))
        rem = float(np.sum((Y - T) ** 2))
        bnd = (1.0 / 16.0) * float(np.sum(W ** 2)) * (float(np.sum((U @ X) ** 2)) ** 2) * float(np.sum((V @ X) ** 2))
        assert rem <= bnd + 1e-9

        # Perturbation bound at all scales
        Ut = U + 0.05 * rng.normal(size=(m, n))
        Vt = V + 0.05 * rng.normal(size=(m, n))
        Yp = W @ (silu(Ut @ X) * (Vt @ X))
        per = float(np.sum((Y - Yp) ** 2))
        dV = Vt @ X - V @ X
        dU = Ut @ X - U @ X
        pbnd = 2.0 * float(np.sum(W ** 2)) * (
            float(np.sum(silu(U @ X) ** 2)) * float(np.sum(dV ** 2))
            + (1.1 ** 2) * float(np.sum(dU ** 2)) * float(np.sum((Vt @ X) ** 2))
        )
        assert per <= pbnd + 1e-9
    print("OK quadratic-remainder tensor bound + all-scale Lipschitz perturbation bound (scales 0.05..10)")


def check_witness():
    U = np.diag([2.0, 1.0])
    V = np.diag([2.0, 1.0])
    W = np.diag([1.0 / 20.0, 1.0])
    X = np.diag([0.1, 0.1])
    Y = W @ (silu(U @ X) * (V @ X))
    Y_seq = np.diag([1.0 / 20.0, 0.0]) @ (silu(np.diag([2.0, 0.0]) @ X) * (np.diag([2.0, 0.0]) @ X))
    Y_jnt = np.diag([0.0, 1.0]) @ (silu(np.diag([0.0, 1.0]) @ X) * (np.diag([0.0, 1.0]) @ X))
    e_seq = float(np.sum((Y - Y_seq) ** 2))
    e_jnt = float(np.sum((Y - Y_jnt) ** 2))
    assert e_jnt < e_seq
    print(f"OK witness: E_joint={e_jnt:.3e} < E_seq={e_seq:.3e} ({e_seq / e_jnt:.1f}x better)")


if __name__ == "__main__":
    check_silu_analysis()
    check_tensor_and_perturbation()
    check_witness()
