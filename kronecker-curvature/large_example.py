"""Exercise a 512-by-512 layer on three paired rank-one samples.

The hypothetical dense size is calculated as an integer only. The process
peak, when reported by the OS, includes the interpreter and fitting workspace.
"""

import sys
import numpy as np

from estimator import fit


def main():
    d, count, q = 512, 3, 2
    rng = np.random.default_rng(1214)
    u = rng.standard_normal((count, d))
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    v = 0.6 * u + 0.8 * rng.standard_normal((count, d)) / np.sqrt(d)
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    g, a = u[:, :, None] * u[:, None, :], v[:, :, None] * v[:, None, :]
    w = rng.standard_normal((d, d))
    w /= np.linalg.norm(w, "fro")
    model = fit(g, a, q=q, prior=1.0 / (d*d), condition_limit=2000.)
    y = model.apply(w)
    score = float(np.sum(w * y))
    if not model.floor - 1e-10 <= score <= model.upper + 1e-10:
        raise ArithmeticError("the tested direction violated the predicted bounds")

    factor_bytes = model.left.nbytes + model.right.nbytes
    dense_bytes = d**4 * np.dtype(np.float64).itemsize
    print(f"Layer {d} x {d}, samples {count}, terms {q}")
    print(f"Stored factors {factor_bytes:,} bytes ({factor_bytes / 2**20:g} MiB)")
    print(f"Dense equivalent {dense_bytes:,} bytes ({dense_bytes / 2**30:g} GiB)")
    print(f"Tested curvature {score:.10g} in [{model.floor:.10g}, {model.upper:.10g}]")
    if sys.platform in ("darwin", "linux"):
        import resource
        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        peak_bytes = peak if sys.platform == "darwin" else peak * 1024
        print(f"Peak resident memory for the process {peak_bytes / 2**20:.1f} MiB")


if __name__ == "__main__":
    main()
