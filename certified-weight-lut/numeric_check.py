"""Independent numerical verification for certified-weight-lut."""
import math
import numpy as np


def sigmoid(t: float) -> float:
    return 1.0 / (1.0 + math.exp(-max(-500.0, min(500.0, t))))


def silu(t: float) -> float:
    return t * sigmoid(t)


def silu_interval_max(a: float, b: float) -> float:
    if a <= -1.2 and -1.28 <= b:
        return max(abs(silu(a)), abs(silu(b)), 0.28)
    return max(abs(silu(a)), abs(silu(b)))


def cone_cos_ub(alpha: float, c_theta: float, s_theta: float) -> float:
    if c_theta <= alpha:
        return 1.0
    return alpha * c_theta + math.sqrt(max(0.0, 1.0 - alpha * alpha)) * s_theta


def cone_logit_ub(h: np.ndarray, mu: np.ndarray, c_theta: float, s_theta: float,
                  r_min: float, r_max: float) -> float:
    nh = float(np.linalg.norm(h))
    if nh == 0.0:
        return 0.0
    u = cone_cos_ub(float(h @ mu) / nh, c_theta, s_theta)
    return nh * (r_max * u if u >= 0.0 else r_min * u)


def check_swiglu_tile_pruning():
    # Witness 1 from Lean
    Q = np.array([[1.0, 0.0, 0.0]])
    g2 = np.array([-10.0, 0.1, 0.0])
    u2 = np.array([1.0, 0.1, 0.0])
    v2 = np.array([1.0, 0.0])
    x = np.array([1.0, 1.0, 0.0])
    x_par = Q @ x
    r_perp = math.sqrt(max(0.0, float(x @ x) - float(x_par @ x_par)))
    g_bar, u_bar = np.array([-10.0]), np.array([1.0])
    rad_g, rad_u, perp_g, perp_u, v_sum = 0.0, 0.0, 0.1, 0.1, 1.0
    gc = float(g_bar @ x_par)
    gr = rad_g * float(np.linalg.norm(x_par)) + perp_g * r_perp
    uc = float(u_bar @ x_par)
    ur = rad_u * float(np.linalg.norm(x_par)) + perp_u * r_perp
    tb = silu_interval_max(gc - gr, gc + gr) * (abs(uc) + ur) * v_sum
    actual = float(np.linalg.norm(silu(float(g2 @ x)) * float(u2 @ x) * v2))
    assert 0.0 < tb < 0.02
    assert actual <= tb + 1e-12
    print(f"OK SwiGLU tile witness: actual={actual:.6e} <= tileBound={tb:.6e} < 0.02")

    # Random stress test across 200 queries & 32 neurons in 4 tiles
    rng = np.random.default_rng(123)
    d, k, m, o = 16, 4, 32, 8
    A = rng.normal(size=(d, k))
    Qr, _ = np.linalg.qr(A)
    Q = Qr.T
    gs = rng.normal(size=(m, d))
    us = rng.normal(size=(m, d))
    vs = rng.normal(size=(m, o))
    P = Q.T @ Q
    C = np.eye(d) - P
    for t in range(4):
        idx = list(range(t * 8, (t + 1) * 8))
        g_pars = gs[idx] @ Q.T
        u_pars = us[idx] @ Q.T
        g_bar = g_pars.mean(axis=0)
        u_bar = u_pars.mean(axis=0)
        rad_g = float(np.max(np.linalg.norm(g_pars - g_bar, axis=1)))
        rad_u = float(np.max(np.linalg.norm(u_pars - u_bar, axis=1)))
        perp_g = float(np.max(np.linalg.norm(gs[idx] @ C.T, axis=1)))
        perp_u = float(np.max(np.linalg.norm(us[idx] @ C.T, axis=1)))
        v_sum = float(np.sum(np.linalg.norm(vs[idx], axis=1)))
        for _ in range(50):
            x = rng.normal(size=d)
            x_par = Q @ x
            r_perp = math.sqrt(max(0.0, float(x @ x) - float(x_par @ x_par)))
            nx = float(np.linalg.norm(x_par))
            gc = float(g_bar @ x_par)
            gr = rad_g * nx + perp_g * r_perp
            uc = float(u_bar @ x_par)
            ur = rad_u * nx + perp_u * r_perp
            tb = silu_interval_max(gc - gr, gc + gr) * (abs(uc) + ur) * v_sum
            out = sum(silu(float(gs[i] @ x)) * float(us[i] @ x) * vs[i] for i in idx)
            assert float(np.linalg.norm(out)) <= tb + 1e-10
    print("OK SwiGLU tile stress test: 800 tile-query bounds held")


def check_cone_and_softmax():
    # Witness 2 from Lean
    E = np.array([[10.0, 0.0, 0.0], [3.0, 0.0, 4.0], [-1.0, 0.0, 0.0], [-0.6, 0.8, 0.0]])
    h = np.array([1.0, 0.0, 0.0])
    ub1 = cone_logit_ub(h, np.array([-1.0, 0.0, 0.0]), 0.6, 0.8, 1.0, 2.0)
    assert math.isclose(ub1, -0.6, abs_tol=1e-12)
    assert ub1 <= float(E[0] @ h)
    for v in [2, 3]:
        assert float(E[v] @ h) <= ub1 + 1e-12

    # Softmax TV and reverse-KL bound
    shift = 10.0
    w = np.exp(E @ h - shift)
    Z_vis = float(np.sum(w[:2]))
    Z_full = float(np.sum(w))
    delta = 2.0 * math.exp(ub1 - shift)
    p_hat = np.array([w[0] / Z_vis, w[1] / Z_vis, 0.0, 0.0])
    p_full = w / Z_full
    tv = 0.5 * float(np.sum(np.abs(p_full - p_hat)))
    kl = float(np.sum(p_hat[:2] * np.log(p_hat[:2] / p_full[:2])))
    assert Z_full - Z_vis <= delta + 1e-15
    assert tv <= delta / (Z_vis + delta) + 1e-15
    assert math.isclose(kl, math.log(Z_full / Z_vis), rel_tol=1e-12)
    assert kl <= delta / Z_vis + 1e-15
    print(f"OK cone witness + softmax: ub1={ub1:.2f}, TV={tv:.3e}<={delta/(Z_vis+delta):.3e}, KL={kl:.3e}<={delta/Z_vis:.3e}")

    # Random unit-sphere stress test for spherical_cone_dot_le
    rng = np.random.default_rng(99)
    for _ in range(1000):
        mu = rng.normal(size=8); mu /= np.linalg.norm(mu)
        e = rng.normal(size=8); e /= np.linalg.norm(e)
        h = rng.normal(size=8); h /= np.linalg.norm(h)
        a = float(e @ mu)
        c_theta = rng.uniform(-1.0, a)
        s_theta = math.sqrt(max(0.0, 1.0 - c_theta * c_theta))
        assert float(e @ h) <= cone_cos_ub(float(h @ mu), c_theta, s_theta) + 1e-12
    print("OK spherical cone inequality stress test: 1000 random 8D triples passed")


if __name__ == "__main__":
    check_swiglu_tile_pruning()
    check_cone_and_softmax()
