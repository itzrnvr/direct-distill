"""Tests for the Kronecker curvature estimator."""

import unittest

import numpy as np

from estimator import fit


def _empirical_action(G, A, W):
    """Apply the paired empirical operator directly, without a dense matrix."""
    result = np.zeros((G.shape[1], A.shape[1]), dtype=np.float64)
    for g, a in zip(G, A):
        result += g @ W @ a.T
    return result / G.shape[0]


def _basis_squared_error(G, A, action):
    """Return the squared Frobenius error summed over matrix basis actions."""
    m = G.shape[1]
    n = A.shape[1]
    total = 0.0
    for i in range(m):
        for j in range(n):
            W = np.zeros((m, n), dtype=np.float64)
            W[i, j] = 1.0
            difference = _empirical_action(G, A, W) - action(W)
            total += float(np.sum(difference * difference))
    return total


def _rayleigh_quotient(action, W):
    """Return <W, action(W)> / <W, W> using the Frobenius inner product."""
    denominator = float(np.sum(W * W))
    numerator = float(np.sum(W * action(W)))
    return numerator / denominator


def _check_scalar_attributes(
    test_case, result, sample_count, prior=0.25, condition_limit=9.0
):
    alpha = sample_count / (sample_count + 1)
    test_case.assertAlmostEqual(result.alpha, alpha, places=14)
    test_case.assertGreaterEqual(result.kept, 0.0)
    test_case.assertGreaterEqual(result.tail, 0.0)

    expected_floor = max(
        (1.0 - alpha) * prior,
        alpha * (result.kept + result.tail) / (condition_limit - 1.0),
    )
    test_case.assertAlmostEqual(result.floor, expected_floor, places=12)
    test_case.assertAlmostEqual(
        result.gamma, result.floor + alpha * result.tail, places=12
    )
    test_case.assertAlmostEqual(
        result.upper, result.gamma + alpha * result.kept, places=12
    )


def _check_rayleigh_between(test_case, action, lower, upper, W):
    quotient = _rayleigh_quotient(action, W)
    tolerance = 1e-10 * max(1.0, abs(lower), abs(upper))
    test_case.assertGreaterEqual(quotient, lower - tolerance)
    test_case.assertLessEqual(quotient, upper + tolerance)


class WitnessTests(unittest.TestCase):
    def test_pq_witness(self):
        P = np.diag([1.0, 0.0])
        Q = np.ones((2, 2)) / 2.0
        G = np.stack((P, Q))
        A = np.stack((P, Q))

        result = fit(G, A, q=2)

        self.assertEqual(result.left.shape, (2, 2, 2))
        self.assertEqual(result.right.shape, (2, 2, 2))
        self.assertAlmostEqual(result.tail, 0.0, places=12)
        self.assertAlmostEqual(result.alpha, 2.0 / 3.0, places=14)
        self.assertAlmostEqual(result.floor, 1.0 / 12.0, places=12)
        self.assertAlmostEqual(result.gamma, 1.0 / 12.0, places=12)

        estimated_error = _basis_squared_error(G, A, result.apply)
        raw_error = _basis_squared_error(G, A, result.raw_action)
        mean_g = G.mean(axis=0)
        mean_a = A.mean(axis=0)
        separate_error = _basis_squared_error(
            G, A, lambda W: mean_g @ W @ mean_a.T
        )

        self.assertAlmostEqual(estimated_error, 1.0 / 24.0, places=12)
        self.assertAlmostEqual(separate_error, 1.0 / 16.0, places=12)
        self.assertAlmostEqual(raw_error, 0.0, places=12)

        null_vector = np.array([[0.0, 1.0], [-1.0, 0.0]])
        np.testing.assert_allclose(
            _empirical_action(G, A, null_vector),
            np.zeros((2, 2)),
            rtol=0.0,
            atol=1e-14,
        )
        np.testing.assert_allclose(
            result.raw_action(null_vector),
            np.zeros((2, 2)),
            rtol=0.0,
            atol=1e-12,
        )

        one_term = fit(G, A, q=1)
        self.assertEqual(one_term.left.shape, (1, 2, 2))
        self.assertEqual(one_term.right.shape, (1, 2, 2))
        self.assertAlmostEqual(one_term.tail, 1.0 / 4.0, places=12)
        self.assertAlmostEqual(one_term.kept, 3.0 / 4.0, places=12)

    def test_diagonal_q2_raw_rayleigh_is_negative_and_estimate_is_positive(self):
        pairs = ((0, 0), (1, 0), (1, 1), (2, 1), (2, 2))
        G = np.zeros((len(pairs), 3, 3), dtype=np.float64)
        A = np.zeros((len(pairs), 3, 3), dtype=np.float64)
        for sample, (i, j) in enumerate(pairs):
            G[sample, i, i] = 1.0
            A[sample, j, j] = 1.0

        result = fit(G, A, q=2)
        _check_scalar_attributes(self, result, len(pairs))

        W = np.zeros((3, 3), dtype=np.float64)
        W[0, 2] = 1.0

        raw_quotient = _rayleigh_quotient(result.raw_action, W)
        estimated_quotient = _rayleigh_quotient(result.apply, W)
        self.assertLess(raw_quotient, 0.0)
        self.assertGreater(estimated_quotient, 0.0)


class EdgeCaseTests(unittest.TestCase):
    def test_single_sample_q2_is_exact_truncation(self):
        G = np.array([[[2.0, 1.0], [1.0, 1.0]]], dtype=np.float64)
        A = np.array([[[3.0, 0.5], [0.5, 1.0]]], dtype=np.float64)

        result = fit(G, A, q=2)
        self.assertEqual(result.left.shape, (2, 2, 2))
        self.assertEqual(result.right.shape, (2, 2, 2))
        self.assertAlmostEqual(result.tail, 0.0, places=12)
        _check_scalar_attributes(self, result, 1)

        raw_error = _basis_squared_error(G, A, result.raw_action)
        self.assertAlmostEqual(raw_error, result.tail * result.tail, places=12)

        W = np.array([[0.25, -1.0], [0.75, 0.5]])
        expected = G[0] @ W @ A[0].T
        np.testing.assert_allclose(
            result.raw_action(W), expected, rtol=1e-12, atol=1e-12
        )

    def test_all_zero_samples(self):
        G = np.zeros((2, 2, 2), dtype=np.float64)
        A = np.zeros((2, 3, 3), dtype=np.float64)

        result = fit(G, A, q=2)
        self.assertEqual(result.left.shape, (2, 2, 2))
        self.assertEqual(result.right.shape, (2, 3, 3))
        _check_scalar_attributes(self, result, 2)

        self.assertAlmostEqual(result.kept, 0.0, places=12)
        self.assertAlmostEqual(result.tail, 0.0, places=12)
        self.assertAlmostEqual(result.floor, 1.0 / 12.0, places=12)
        self.assertAlmostEqual(result.gamma, result.floor, places=12)
        self.assertAlmostEqual(result.upper, result.gamma, places=12)
        np.testing.assert_allclose(result.left, np.zeros((2, 2, 2)), atol=1e-14)
        np.testing.assert_allclose(result.right, np.zeros((2, 3, 3)), atol=1e-14)

        W = np.array([[0.5, -1.0, 2.0], [1.5, 0.0, -0.5]])
        np.testing.assert_allclose(
            result.raw_action(W), np.zeros((2, 3)), rtol=0.0, atol=1e-14
        )
        _check_rayleigh_between(
            self, result.apply, result.floor, result.upper, W
        )


class RandomTests(unittest.TestCase):
    def test_seeded_psd_nonsquare_samples_for_several_q(self):
        rng = np.random.default_rng(20261227)
        sample_count, m, n = 6, 3, 4
        left_raw = rng.standard_normal((sample_count, m, m))
        right_raw = rng.standard_normal((sample_count, n, n))
        G = left_raw @ left_raw.swapaxes(1, 2)
        A = right_raw @ right_raw.swapaxes(1, 2)
        G = 0.5 * (G + G.swapaxes(1, 2))
        A = 0.5 * (A + A.swapaxes(1, 2))

        for q in (1, 2, 5, 8):
            with self.subTest(q=q):
                result = fit(G, A, q=q, condition_limit=1.5)

                self.assertEqual(result.left.shape, (q, m, m))
                self.assertEqual(result.right.shape, (q, n, n))
                _check_scalar_attributes(
                    self,
                    result,
                    sample_count,
                    prior=0.25,
                    condition_limit=1.5,
                )
                scale = max(1.0, abs(result.floor), abs(result.upper))
                self.assertLessEqual(
                    result.upper, 1.5 * result.floor + 1e-11 * scale
                )

                raw_error = _basis_squared_error(G, A, result.raw_action)
                np.testing.assert_allclose(
                    raw_error,
                    result.tail * result.tail,
                    rtol=1e-10,
                    atol=1e-10,
                )

                for i in range(m):
                    for j in range(n):
                        W = np.zeros((m, n), dtype=np.float64)
                        W[i, j] = 1.0
                        _check_rayleigh_between(
                            self, result.apply, result.floor, result.upper, W
                        )

                for _ in range(4):
                    W = rng.standard_normal((m, n))
                    self.assertEqual(result.raw_action(W).shape, (m, n))
                    self.assertEqual(result.apply(W).shape, (m, n))
                    _check_rayleigh_between(
                        self, result.apply, result.floor, result.upper, W
                    )


class ValidationTests(unittest.TestCase):
    def setUp(self):
        self.G = np.stack((np.eye(2), np.full((2, 2), 0.5)))
        self.A = np.stack((np.diag([1.0, 2.0]), np.eye(2)))

    def test_rejects_unequal_sample_counts(self):
        with self.assertRaises(ValueError):
            fit(self.G[:1], self.A, q=1)

    def test_rejects_no_samples(self):
        empty = np.zeros((0, 2, 2), dtype=np.float64)
        with self.assertRaises(ValueError):
            fit(empty, empty, q=1)

    def test_rejects_q_outside_valid_range(self):
        for q in (0, -1, 4, 5):
            with self.subTest(q=q):
                with self.assertRaises(ValueError):
                    fit(self.G, self.A, q=q)

    def test_rejects_negative_eigenvalues(self):
        G_bad = self.G[:1].copy()
        G_bad[0, 1, 1] = -0.25
        with self.subTest(input="G"):
            with self.assertRaises(ValueError):
                fit(G_bad, self.A[:1], q=1)

        A_bad = self.A[:1].copy()
        A_bad[0, 1, 1] = -0.25
        with self.subTest(input="A"):
            with self.assertRaises(ValueError):
                fit(self.G[:1], A_bad, q=1)

    def test_rejects_nonsymmetric_inputs(self):
        G_bad = self.G[:1].copy()
        G_bad[0, 0, 1] = 1.0
        G_bad[0, 1, 0] = 0.0
        with self.subTest(input="G"):
            with self.assertRaises(ValueError):
                fit(G_bad, self.A[:1], q=1)

        A_bad = self.A[:1].copy()
        A_bad[0, 0, 1] = 1.0
        A_bad[0, 1, 0] = 0.0
        with self.subTest(input="A"):
            with self.assertRaises(ValueError):
                fit(self.G[:1], A_bad, q=1)

    def test_rejects_nonfinite_inputs(self):
        for value in (np.nan, np.inf, -np.inf):
            G_bad = self.G[:1].copy()
            G_bad[0, 0, 0] = value
            with self.subTest(input="G", value=value):
                with self.assertRaises(ValueError):
                    fit(G_bad, self.A[:1], q=1)

            A_bad = self.A[:1].copy()
            A_bad[0, 0, 0] = value
            with self.subTest(input="A", value=value):
                with self.assertRaises(ValueError):
                    fit(self.G[:1], A_bad, q=1)

    def test_rejects_nonpositive_prior(self):
        for prior in (0.0, -0.25):
            with self.subTest(prior=prior):
                with self.assertRaises(ValueError):
                    fit(self.G, self.A, q=1, prior=prior)

    def test_rejects_condition_limit_at_most_one(self):
        for condition_limit in (1.0, 0.5):
            with self.subTest(condition_limit=condition_limit):
                with self.assertRaises(ValueError):
                    fit(
                        self.G,
                        self.A,
                        q=1,
                        condition_limit=condition_limit,
                    )


if __name__ == "__main__":
    unittest.main()
