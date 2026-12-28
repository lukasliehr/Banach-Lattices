"""Finite regression checks for the proof text. No external Python dependencies.

These test identities and normalizations. They cannot establish infinite-dimensional
claims. Run with python3 scripts/check_estimates.py or make check.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, sqrt
from unittest import TestCase, main


class Estimates(TestCase):
    def test_sign_moments(self):
        for a in product(range(-2, 3), repeat=4):
            z = [sum(x * y for x, y in zip(a, s)) for s in product([-1, 1], repeat=4)]
            second = sum(x*x for x in a)
            self.assertEqual(sum(t*t for t in z), len(z) * second)
            self.assertEqual(sum(t**4 for t in z), len(z) * (3*second**2 - 2*sum(x**4 for x in a)))
            self.assertLessEqual(len(z)**2 * second, 3 * sum(map(abs, z))**2)

    def test_rotation_and_projection(self):
        # Q1 and Q5 use all sixteen powers of this one matrix.
        a, b = sqrt(2+sqrt(2))/2, sqrt(2-sqrt(2))/2
        u = [(1., 0.)]
        for _ in range(15):
            x, y = u[-1]
            u.append((a*x-b*y, b*x+a*y))
        for i, j in product(range(2), repeat=2):
            self.assertAlmostEqual(sum(v[i]*v[j] for v in u), 8 * (i == j), places=12)
        for s in range(5):
            for l in range(9):
                indices = {(s+l) % 16, (s-l) % 16}
                for i in range(2):
                    self.assertAlmostEqual(sum(u[k][i] for k in indices),
                                           len(indices)*u[l][0]*u[s][i], places=12)
        # Equality of the octagon laws for both reflections and all three shifts.
        for s in (0, 2, 4):
            for sign in (-1, 1):
                self.assertEqual(sorted((s+2*sign*l) % 16 for l in range(8)), list(range(0, 16, 2)))

    def test_q7_truncation(self):
        # Pythagorean triples avoid rounding the difference of two square roots.
        for a, b, u, m, e in product(range(1, 7), range(1, 7), range(1, 8),
                                     (Q(1, 3), 1, 2, 5), (Q(1, 4), Q(1, 2), 1)):
            old, y, new = abs(a*a-b*b), 2*a*b, a*a+b*b
            if y <= u:
                inc = min(new, m*u) - min(old, m*u)
                self.assertLessEqual(y, Q(new, m) + e*u + Q(2*m, e)*inc)

    def test_a1_counts(self):
        # Exact integer check at the common base dimension and its first doubling.
        self.assertLess(9**16, 8**17)
        for d in (1024, 2048):
            ball = sum(comb(d, j) for j in range(d//16+1))
            self.assertLess(ball, 2**(3*d//8))
            self.assertLess(Q(1, 2**(d//8)) + Q(d, 2**(d//2)), 1)
            self.assertLess(Q(4*d, 2**(d//16)) + Q(16*d*d, 2**(3*d//8)), 1)

    def test_a1_fibers_and_oriented_coverage(self):
        # Small instance of the finite identities, not of the asymptotic construction.
        # Six coordinate forms, twelve one-bit labels of degree > 2, radius one.
        points = range(64)
        forms = [1 << i for i in range(6)]
        labels = [v for v in points if v.bit_count() >= 3][:12]

        def sign(mask, x):
            return (-1)**((mask & x).bit_count())

        for v, w in combinations(labels, 2):
            for s, t in product((-1, 1), repeat=2):
                count = sum(sign(v, x) == s and sign(w, x) == t for x in points)
                self.assertEqual(count, 16)
        for label in labels:
            # Gram matrix on either fiber for the entire low degree subspace.
            for f, g in product([0] + forms, repeat=2):
                total = sum(sign(f ^ g, x) for x in points if sign(label, x) == 1)
                self.assertEqual(total, 32 * (f == g))
        for x, y in product(points, repeat=2):
            oriented = sum(sign(f, x) == s and sign(f, y) == -s
                           for f in forms for s in (-1, 1))
            self.assertEqual(oriented, (x ^ y).bit_count())
            self.assertGreaterEqual(16 * oriented, len(forms) * (x != y))

    def test_a2_rank_one_order(self):
        # A non-symmetric rank-one map detects swapping A and B in the trace pairing.
        weights, f, phi = (1, 2, 3, 4), (7, 11, 5, 1), (2, 3, 9, 8)
        for bit in (1, 2):
            for value in (0, bit):
                a = [int(i & bit == value) for i in range(4)]
                b = [1-t for t in a]
                functional = [Q(t*w, 10) for t, w in zip(b, weights)]
                self.assertEqual(sum(x*y for x, y in zip(a, functional)), 0)
                uf = [x*sum(y*z for y, z in zip(functional, f)) for x in a]
                sa = [x*sum(y*z for y, z in zip(phi, a)) for x in f]
                self.assertEqual(sum(x*y for x, y in zip(phi, uf)),
                                 sum(x*y for x, y in zip(functional, sa)))


if __name__ == "__main__":
    main()
