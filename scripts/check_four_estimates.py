"""Exact finite checks of the four proof plans. These do not prove the limit arguments."""
from fractions import Fraction as Q
from itertools import combinations, product
from unittest import TestCase, main


def k_value(x, weights, t):
    """Minimize t*b + max(0, max_i w_i (|x_i|-b)) at all the breakpoints."""
    lines = [(w * abs(a), w) for a, w in zip(x, weights)] + [(0, 0)]
    points = {Q(0)}
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d:
            y = Q(a - c, b - d)
            if y >= 0:
                points.add(y)
    return min(t*y + max(a-b*y for a, b in lines) for y in points)


def clipped_value(x, weights, t, aux=0):
    """Use a bound on the smaller endpoint and clip every scalar entry."""
    lines = [(abs(a), Q(1, w)) for a, w in zip(x, weights)] + [(aux, Q(0))]
    points = {Q(0)}
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d and (a - c)/(b - d) >= 0:
            points.add((a - c)/(b - d))
    return min(s + t*max(a-b*s for a, b in lines) for s in points)


class RieszKantorovich(TestCase):
    def test_lines(self):
        # Two field sizes in the finite selection lemma, with
        # F₄ represented by a+bX modulo X²+X+1.
        def mul(x, y):
            a, b, c, d = x % 2, x // 2, y % 2, y // 2
            return (a*c + b*d) % 2 + 2*((a*d + b*c + b*d) % 2)

        for p in (2, 4):
            space = set(product(range(p), repeat=4))
            scores = {v: 1 + (sum((a + 3)**(i+1) for i, a in enumerate(v)) % 13)
                      for v in space}
            partitions = []
            for slope in range(p):
                blocks = [{(x, mul(slope, x) ^ r, s, t) for x in range(p)}
                          for r, s, t in product(range(p), repeat=3)]
                self.assertEqual(set.union(*blocks), space)
                self.assertEqual(sum(map(len, blocks)), p**4)
                peak = max(sum(scores[v] for v in b) for b in blocks)
                self.assertGreaterEqual(peak * p**3, sum(scores.values()))
                partitions.append(blocks)
            for family, other in combinations(partitions, 2):
                self.assertLessEqual(max(len(a & b) for a in family for b in other), 1)

    def test_distinct_images(self):
        # The source contains two copies mapping to each B vertex.
        pi = [0, 1, 2, 1, 2, 3, 3]
        terms = [(v, q, (i+2)*(q+3)) for i, v in enumerate(pi) for q in range(4)
                 if v != q]
        all_scores = [sum(w for p, q, w in terms if not coloring[p] and coloring[q])
                      for coloring in product((False, True), repeat=4)]
        self.assertEqual(4*sum(all_scores), len(all_scores)*sum(w for _, _, w in terms))


class Calderon(TestCase):
    def test_weighted_rows_and_selection(self):
        for b in product((Q(0), Q(1, 7), Q(1)), repeat=3):
            weights = [2**(n*n) for n in range(1, 4)]
            for t in (Q(1, 4), 1, 2, 4, 16, 200, 512, 2048):
                self.assertEqual(k_value(b, weights, t), clipped_value(b, weights, t))
                self.assertGreaterEqual(clipped_value(b, weights, t, Q(1, 3)), Q(t, 3))
                self.assertEqual(k_value(b, weights, t),
                                 k_value(list(reversed(b)), list(reversed(weights)), t))
                self.assertEqual(k_value([z for x in b for z in (0, x)], sorted(weights*2), t),
                                 k_value([z for x in b for z in (x, 0)], sorted(weights*2), t))
            for n, w in enumerate(weights):
                score = [abs(a)*min(1, Q(wi, w)) for a, wi in zip(b, weights)]
                k = k_value(b, weights, w)
                self.assertLessEqual(w*max(score), k)
                self.assertLessEqual(k, 2*w*max(score))
                if max(score):
                    i = score.index(max(score))
                    c = k / (w*abs(b[i]))
                    self.assertLessEqual(c, 2)
                    self.assertLessEqual(w*c, 2*weights[i])

    def test_obstruction_margin(self):
        eta = Q(1, 50)
        # At C/m < 1/100 the test diagonal is larger than this estimate.
        lower = Q(3, 4) - (3*eta + Q(4, 100))
        self.assertGreater(lower, Q(1, 2))
        self.assertGreater(lower, 2*eta)

    def test_colors_against_a_dependent_choice(self):
        # The target can see every color. Check the orthogonality argument
        # against a target chosen by majority, breaking ties by first index.
        for k, n in [(2, 5), (3, 5), (4, 4)]:
            words = list(product(range(k), repeat=n))
            choice = [max(range(k), key=word.count) for word in words]
            for j in range(k):
                u = [[Q(word[i] == j) - Q(1, k) for word in words] for i in range(n)]
                v = [Q(c == j) for c in choice]

                def pair(a, b):
                    return sum(x*y for x, y in zip(a, b)) / len(words)

                for a, b in combinations(u, 2):
                    self.assertEqual(pair(a, b), 0)
                self.assertLessEqual(sum(pair(a, v)**2 for a in u),
                                     Q(k-1, k*k)*pair(v, v))


class FremlinX(TestCase):
    def test_signed_diagonal(self):
        # Three vertices with two clopen cells each. The last vertex
        # is outside the chosen support and its output must cancel.
        n = 6
        matrix = [[(i - 3)*(j+1) + 1 for j in range(n)] for i in range(n)]
        z = [5, -2, 0, 7, 0, 0]
        vals = [0]*n
        for sign in product((-1, 1), repeat=4):
            e = sign + (1, 1)
            for i in range(n):
                vals[i] += sum(e[i]*matrix[i][j]*e[j]*z[j] for j in range(n))
        self.assertEqual(vals, [16*matrix[i][i]*z[i] for i in range(n)])

    def test_vertex_incidence(self):
        for k in range(2, 6):
            faces = [set(combinations(h, k-1)) for h in combinations(range(k+4), k)]
            for f, g in combinations(faces, 2):
                self.assertLessEqual(len(f & g), 1)
            self.assertTrue(all(len(f) == k for f in faces))

    def test_triangle(self):
        # Test the edge bound and the exact transition to 7/6.
        for c in (Q(1), Q(7, 6), Q(2)):
            d = c-1
            self.assertEqual(1 >= 2*(1-3*d), c >= Q(7, 6))
            for u, v in product(range(-2, 3), repeat=2):
                a, b = Q(u, 2), Q(v, 2)
                self.assertEqual(max(abs(1+a-b), abs(1-a+b)) <= c, abs(a-b) <= d)


class FremlinAB(TestCase):
    def test_prefix_intervals(self):
        for digits in product(range(4), repeat=4):
            def prefix(t):
                for m in reversed(digits):
                    t = Q(1, 2**m) * (1-t/2)
                return t

            a, b = sorted((prefix(Q(0)), prefix(Q(1))))
            point = prefix(Q(2, 3))
            self.assertTrue(a < point < b)
            self.assertLessEqual(b-a, Q(1, 2**len(digits)))
            # Decode even prefixes with some zero entries.
            for m in digits:
                self.assertTrue(Q(1, 2**(m+1)) < point < Q(1, 2**m))
                point = 2 - 2**(m+1)*point
            self.assertEqual(point, Q(2, 3))

    def test_cost_and_escaping_support(self):
        for scale in (Q(11, 10), Q(2), Q(17, 3)):
            for n in range(1, 9):
                def weight(j, d):
                    return scale**(-min(n, j+d))

                for j, d in product(range(n+2), range(n+1)):
                    self.assertEqual(weight(j, min(n, d+1)), weight(j+1, d))
                    self.assertLessEqual(weight(j+1, d), weight(j, d))
                    self.assertLessEqual(weight(j, d), scale*weight(j+1, d))
                self.assertEqual(weight(0, 0)/weight(n, 0), scale**n)

        support = [(), (2,), (1, 4), (3, 5), (1, 4, 7), (1, 2, 3), (2, 3)]
        parents = {t[:-1] for t in support}
        for fixed_size in range(len(parents)+1):
            for subset in combinations(sorted(parents), fixed_size):
                fixed = set(subset) | {()}
                before = {t: 1 + len(t) for t in parents}
                after = dict(before)
                for t in support:
                    if t[:-1] not in fixed:
                        after[t[:-1]] = max(after[t[:-1]], t[-1]+1)

                def active(t, coordinates):
                    return all(coordinates.get(t[:i], 1) <= a for i, a in enumerate(t))

                for t in support:
                    if active(t, after):
                        self.assertIn(t[:-1], fixed)
                        self.assertTrue(active(t[:-1], before))


if __name__ == "__main__":
    main()
