"""Regression tests for the matrix-free weighted subspace example."""

import unittest
import numpy as np
from estimator import fit
from weighted_demo import reversal, weighted_action


class WeightedTests(unittest.TestCase):
    def test_reversal_with_strict_gaps(self):
        truth, sep, est = reversal()
        for z, expected, axis in ((truth, [3/4, 16/25], 0), (sep, [3/8, 8/25], 0),
                                  (est.matrix, [7/12, 16/25], 1)):
            np.testing.assert_allclose(z @ z.T, np.diag(expected), atol=3e-12, rtol=0.)
            u, sigma, _ = np.linalg.svd(z, full_matrices=False)
            self.assertGreater(sigma[0], sigma[1])
            self.assertEqual(np.argmax(abs(u[:, 0])), axis)
        self.assertLessEqual(est.remainder_bound, 1e-12)

    def test_nondiagonal_witness(self):
        p, q = np.diag([1., 0.]), np.full((2, 2), 0.5)
        data = np.array([p, q])
        model = fit(data, data)
        w = np.array([[0.5, -1.], [0.75, 0.25]])
        # The normalized P+Q and P-Q are the two nonzero directions of M.
        v1, v2 = (p + q) / np.sqrt(3), p - q
        w1, w2 = np.sum(w * v1) * v1, np.sum(w * v2) * v2
        ref = np.sqrt(7/12) * w1 + 0.5 * w2 + np.sqrt(1/12) * (w - w1 - w2)
        approx = weighted_action(model, w, tolerance=1e-11)
        self.assertLessEqual(np.linalg.norm(ref - approx.matrix), approx.remainder_bound + 2e-14)
        self.assertAlmostEqual(np.sum(w * model.apply(w)), np.sum(approx.matrix**2), places=9)

    def test_isotropic_and_zero(self):
        z = np.zeros((1, 3, 3))
        model = fit(z, z)
        w = np.arange(9.).reshape(3, 3)
        result = weighted_action(model, w)
        self.assertEqual(result.terms, 0)
        self.assertEqual(result.remainder_bound, 0.)
        np.testing.assert_allclose(result.matrix, np.sqrt(model.gamma) * w)
        np.testing.assert_array_equal(weighted_action(model, z[0]).matrix, z[0])

    def test_cannot_certify_and_validation(self):
        g = np.array([np.diag([1., 0.])])
        model = fit(g, g)
        with self.assertRaises(ArithmeticError):
            weighted_action(model, g[0], max_terms=0)
        for kw in ({"tolerance": 0.}, {"max_terms": -1}, {"max_terms": 2.5}):
            with self.assertRaises(ValueError):
                weighted_action(model, g[0], **kw)
        for w in (np.zeros((2, 3)), np.full((2, 2), np.inf), g[0].astype(complex)):
            with self.assertRaises(ValueError):
                weighted_action(model, w)


if __name__ == "__main__":
    unittest.main()
