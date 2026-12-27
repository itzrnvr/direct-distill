"""Reproducible checks on small, rectangular, repeated, and zero samples."""

import math
import sys

import numpy as np

from estimator import fit


SEED = 20261227
TOLERANCE = 1e-10
SHAPES = ((2, 2, 1), (3, 5, 3), (6, 4, 4), (4, 4, 12), (7, 3, 2))
CONDITION_LIMITS = (1.1, 2.0, 9.0, 100.0)


def _sample_array(rng, sample_count, dimension, case):
    """Build PSD Y @ Y.T samples, then enforce zero and repeated entries."""
    samples = np.empty((sample_count, dimension, dimension), dtype=np.float64)
    for index in range(sample_count):
        rank = int(rng.integers(1, dimension + 1))
        y = rng.standard_normal((dimension, rank))
        samples[index] = y @ y.T

    zero_count = 0
    repeated_factors = 0
    if sample_count == 1:
        if (case // 5) % 2 == 0:
            samples[0] = 0.0
            zero_count = 1
    elif sample_count == 2:
        if (case // 5) % 2 == 0:
            samples[case % 2] = 0.0
            zero_count = 1
        else:
            samples[1] = samples[0]
            repeated_factors = 1
    else:
        zero_index = case % sample_count
        source_index = (zero_index + 1) % sample_count
        repeated_index = (zero_index + 2) % sample_count
        samples[zero_index] = 0.0
        samples[repeated_index] = samples[source_index]
        zero_count = 1
        repeated_factors = 1

    return samples, zero_count, repeated_factors


def _empirical_action(G, A, w):
    """Recompute (sum_i G[i] @ W @ A[i].T) / N directly."""
    out = np.zeros((G.shape[1], A.shape[1]), dtype=np.float64)
    for g, a in zip(G, A):
        out += g @ w @ a.T
    out /= G.shape[0]
    return out


def main():
    rng = np.random.default_rng(SEED)

    cases = 0
    basis_actions = 0
    random_w_count = 0
    zero_factors = 0
    repeated_factors = 0

    checks = 0
    failures = 0
    fail_tail = 0
    fail_energy = 0
    fail_lower = 0
    fail_upper = 0
    fail_condition = 0

    worst_tail_abs = 0.0
    worst_tail_rel = 0.0
    worst_energy_abs = 0.0
    worst_energy_rel = 0.0
    worst_lower_abs = 0.0
    worst_lower_rel = 0.0
    worst_upper_abs = 0.0
    worst_upper_rel = 0.0
    worst_condition_ratio = 0.0
    worst_condition_abs = 0.0
    worst_condition_rel = 0.0

    for case in range(100):
        m, n, sample_count = SHAPES[case % len(SHAPES)]
        q = 1 + ((case // 5) % (min(m * m, n * n) - 1))
        condition_limit = CONDITION_LIMITS[case % len(CONDITION_LIMITS)]

        G, g_zeros, g_repeats = _sample_array(rng, sample_count, m, case)
        A, a_zeros, a_repeats = _sample_array(rng, sample_count, n, case)
        zero_factors += g_zeros + a_zeros
        repeated_factors += g_repeats + a_repeats

        result = fit(G, A, q=q, condition_limit=condition_limit)

        tail_squared_error = 0.0
        full_energy = 0.0
        for row in range(m):
            for column in range(n):
                w = np.zeros((m, n), dtype=np.float64)
                w[row, column] = 1.0
                empirical = _empirical_action(G, A, w)
                approximation = result.raw_action(w)
                difference = empirical - approximation
                tail_squared_error += float(np.sum(difference * difference))
                full_energy += float(np.sum(empirical * empirical))
                basis_actions += 1

        measured_tail = math.sqrt(tail_squared_error)
        tail_scale = max(1.0, math.sqrt(full_energy))
        tail_abs = abs(measured_tail - result.tail)
        tail_rel = tail_abs / tail_scale
        checks += 1
        worst_tail_abs = max(worst_tail_abs, tail_abs)
        worst_tail_rel = max(worst_tail_rel, tail_rel)
        if not (math.isfinite(tail_rel) and tail_rel <= TOLERANCE):
            failures += 1
            fail_tail += 1

        retained_plus_tail = result.tail * result.tail + result.kept * result.kept
        energy_scale = max(1.0, full_energy)
        energy_abs = abs(retained_plus_tail - full_energy)
        energy_rel = energy_abs / energy_scale
        checks += 1
        worst_energy_abs = max(worst_energy_abs, energy_abs)
        worst_energy_rel = max(worst_energy_rel, energy_rel)
        if not (math.isfinite(energy_rel) and energy_rel <= TOLERANCE):
            failures += 1
            fail_energy += 1

        for _ in range(10):
            w = rng.standard_normal((m, n))
            applied = result.apply(w)
            denominator = float(np.sum(w * w))
            numerator = float(np.sum(w * applied))
            quotient = numerator / denominator
            if not math.isfinite(quotient):
                raise ArithmeticError(f"nonfinite quadratic form at case {case}")
            random_w_count += 1

            bound_scale = max(
                1.0, abs(result.floor), abs(result.upper), abs(quotient)
            )
            lower_abs = max(0.0, result.floor - quotient)
            lower_rel = lower_abs / bound_scale
            checks += 1
            worst_lower_abs = max(worst_lower_abs, lower_abs)
            worst_lower_rel = max(worst_lower_rel, lower_rel)
            if not (math.isfinite(lower_rel) and lower_rel <= TOLERANCE):
                failures += 1
                fail_lower += 1

            upper_abs = max(0.0, quotient - result.upper)
            upper_rel = upper_abs / bound_scale
            checks += 1
            worst_upper_abs = max(worst_upper_abs, upper_abs)
            worst_upper_rel = max(worst_upper_rel, upper_rel)
            if not (math.isfinite(upper_rel) and upper_rel <= TOLERANCE):
                failures += 1
                fail_upper += 1

        condition_ratio = result.upper / result.floor
        condition_scale = max(1.0, abs(condition_limit))
        condition_abs = max(0.0, condition_ratio - condition_limit)
        condition_rel = condition_abs / condition_scale
        checks += 1
        worst_condition_ratio = max(worst_condition_ratio, condition_ratio)
        worst_condition_abs = max(worst_condition_abs, condition_abs)
        worst_condition_rel = max(worst_condition_rel, condition_rel)
        if not (
            math.isfinite(condition_ratio)
            and condition_rel <= TOLERANCE
        ):
            failures += 1
            fail_condition += 1

        cases += 1

    exit_code = 1 if failures else 0
    lines = [
        f"seed={SEED}",
        f"cases={cases}",
        f"basis_actions={basis_actions}",
        f"random_w={random_w_count}",
        f"zero_factors={zero_factors}",
        f"repeated_factors={repeated_factors}",
        f"checks={checks}",
        f"failures={failures}",
        f"fail_tail={fail_tail}",
        f"fail_energy={fail_energy}",
        f"fail_lower={fail_lower}",
        f"fail_upper={fail_upper}",
        f"fail_condition={fail_condition}",
        f"worst_tail_abs={worst_tail_abs:.17g}",
        f"worst_tail_rel={worst_tail_rel:.17g}",
        f"worst_energy_abs={worst_energy_abs:.17g}",
        f"worst_energy_rel={worst_energy_rel:.17g}",
        f"worst_lower_violation_abs={worst_lower_abs:.17g}",
        f"worst_lower_violation_rel={worst_lower_rel:.17g}",
        f"worst_upper_violation_abs={worst_upper_abs:.17g}",
        f"worst_upper_violation_rel={worst_upper_rel:.17g}",
        f"worst_condition_ratio={worst_condition_ratio:.17g}",
        f"worst_condition_violation_abs={worst_condition_abs:.17g}",
        f"worst_condition_violation_rel={worst_condition_rel:.17g}",
        f"exit_code={exit_code}",
    ]
    report = "\n".join(lines) + "\n"
    sys.stdout.write(report)
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
