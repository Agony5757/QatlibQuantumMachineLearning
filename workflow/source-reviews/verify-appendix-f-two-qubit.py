"""Check the rational moment blocks of the two-qubit Appendix F witness."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product


Q = Fraction
INDICES = tuple(range(4))
PERMUTATIONS = tuple(permutations(INDICES))
PAIRS = tuple(combinations_with_replacement(INDICES, 2))
WALSH = tuple(
    tuple(Q((-1) ** ((row & col).bit_count()), 2) for col in INDICES)
    for row in INDICES
)


def permutation_moments(i, k, j, l):
    symmetric = alternating = cross = Q(0)
    for rows, cols in product(PERMUTATIONS, repeat=2):
        x = WALSH[rows[i]][cols[j]] * WALSH[rows[k]][cols[l]]
        y = WALSH[rows[i]][cols[l]] * WALSH[rows[k]][cols[j]]
        if i == k or j == l:
            symmetric += (1 if i == k and j == l else 2) * x**2
        else:
            symmetric += (x + y)**2
            alternating += (x - y)**2
            cross += (x + y) * (x - y)
    return tuple(moment / len(PERMUTATIONS)**2 for moment in (symmetric, alternating, cross))


def main():
    for i, k in product(INDICES, repeat=2):
        assert sum(WALSH[i][j] * WALSH[k][j] for j in INDICES) == (i == k)
    for row, col in product(INDICES, repeat=2):
        assert WALSH[row][col]**2 == Q(1, 4)

    relative = set()
    for (i, k), (j, l) in product(PAIRS, repeat=2):
        symmetric, alternating, cross = permutation_moments(i, k, j, l)
        assert cross == 0
        if i == k and j == l:
            assert (symmetric, alternating) == (Q(1, 16), 0)
        elif i == k or j == l:
            assert (symmetric, alternating) == (Q(1, 8), 0)
        else:
            assert (symmetric, alternating) == (Q(1, 12), Q(1, 6))
            relative.add(6 * alternating)
        relative.add(10 * symmetric)

    assert relative == {Q(5, 8), Q(5, 4), Q(5, 6), Q(1)}
    epsilon = Q(3, 8)
    assert all(1 - epsilon <= value <= 1 + epsilon for value in relative)
    haar_variance = Q(1, 10) + Q(1, 10) - 2 * Q(1, 20)
    assert 0 < (1 - epsilon) * haar_variance == Q(1, 16)
    print("PASS: 100 phase blocks; (F2) with epsilon = 3/8; variance 0 < 1/16.")


if __name__ == "__main__":
    main()
