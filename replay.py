"""Exact finite controls for the diagonal LTI statements; no SDP solver needed."""
from fractions import Fraction
from itertools import product


def cyclic_costs(word, cost):
    return [cost(a, b) for a, b in zip(word, word[1:] + word[:1])]


def truncated_square(edges, last_offset):
    return sum(
        edge * (edge + 2 * sum(edges[(i+j) % len(edges)] for j in range(1, last_offset + 1)))
        for i, edge in enumerate(edges)
    )


def gap(alphabet, length, cost):
    levels = {sum(cyclic_costs(word, cost)) for word in product(range(alphabet), repeat=length)}
    return min(level for level in levels if level > 0)


def run():
    for q in range(3, 7):
        def cost(a, b):
            return Fraction(0 if a == b else 1 if (b-a) % q == 1 else q, q)

        assert gap(q, q, cost) == 1
        for n in range(2, 15):
            word = tuple(color for color in range(q) for _ in range(2*n))
            edges = cyclic_costs(word, cost)
            assert sum(edges) == 1
            for last_offset in (max(0, n-3), n-2):
                assert truncated_square(edges, last_offset) == Fraction(1, q)
        print(f"q={q}: periodic gap 1 at N=q, exact LTI upper witnesses at n=2..14")

    # 0 is the only zero-cycle vertex, though the zero graph also has edge 1 -> 2.
    costs = ((0, 2, 4), (3, 2, 0), (1, 3, 2))
    cost = lambda a, b: costs[a][b]
    for length in range(3, 8):
        assert gap(3, length, cost) == 3
    # At radius three this particular instance reaches the proof's local criterion
    # earlier than the general bound d*ceil(Delta/alpha)=9.
    radius = 3
    for word in product(range(3), repeat=2*radius + 2):
        edges = [cost(a, b) for a, b in zip(word, word[1:])]
        assert edges[radius] * (sum(edges) - 3) >= 0
    print("asymmetric three-symbol control: periodic gap 3, positive centered certificate at n=8")


if __name__ == "__main__":
    run()
