"""Check the pure-forest certificate from explicit composites and exact fractions."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
import json
from math import prod


EPSILON = Fraction(1, 10**12)


def verify_witness(n, kind, witness):
    assert n >= 3 and n % 2 == 1
    if kind == "factor":
        assert 1 < witness < n and n % witness == 0
    else:
        assert kind == "strong" and 1 < witness < n
        odd = n-1
        exponent = 0
        while odd % 2 == 0:
            odd //= 2
            exponent += 1
        assert pow(witness, odd, n) != 1
        assert all(pow(witness, odd * 2**k, n) != n-1 for k in range(exponent))


def verify(certificate):
    cutoff = certificate["cutoff"]
    limit = certificate["bound_limit"]
    assert 3 <= cutoff <= limit
    assert certificate["require_three"] is False
    composite = set()
    for n, kind, witness in certificate["witnesses"]:
        verify_witness(n, kind, witness)
        assert n not in composite
        composite.add(n)
    assert 3 not in composite

    exponent = (limit+1).bit_length()
    assert exponent >= 3
    if exponent % 2 == 0:
        exponent += 1
    unknown_mersenne = Fraction(8, 3 * 2**exponent)
    mersennes = tuple(2**k-1 for k in range(2, exponent)
                      if 2**k-1 <= limit and 2**k-1 not in composite)
    unknown_per_child = Fraction(2, limit+1)

    def first_leaf(product, processed):
        shifted = 2*product
        while shifted <= processed+1 or shifted-1 in composite:
            shifted *= 2
        return shifted-1 if shifted-1 <= limit else None

    visited = oversized = deficient = 0
    largest = 0
    stack = [(2, (), Fraction(1))]
    while stack:
        processed, free, head = stack.pop()
        visited += 1
        largest = max(largest, processed)
        if head > 2:
            oversized += 1
            continue
        outer_mersennes = tuple(p for p in mersennes if p > processed)
        mersenne_deficit = unknown_mersenne + sum(Fraction(2, p+1) for p in outer_mersennes)
        candidates = [(outer_mersennes[0], ())] if outer_mersennes else []
        charge = {q: unknown_per_child for q in free}
        for size in range(1, len(free)+1):
            for children in combinations(free, size):
                p = first_leaf(prod(children), processed)
                if p is None:
                    continue
                candidates.append((p, children))
                share = Fraction(2, size*(p+1))
                for q in children:
                    charge[q] = max(charge[q], share)
        bound = mersenne_deficit + sum(charge.values())
        if 1-head/2-bound >= EPSILON:
            deficient += 1
            continue
        assert candidates, (processed, free, head, bound)
        least = min(p for p, _ in candidates)
        assert processed < least <= cutoff, (processed, free, head, bound)
        stack.append((least, free, head))
        for p, used in candidates:
            if p == least:
                unused = tuple(q for q in free if q not in used)
                stack.append((p, (*unused, p), head*(1+Fraction(1, p))))

    # These constants also exclude a finite solution with contaminated leaves.
    t = Fraction(1, 10**13)
    assert t*cutoff < 1
    assert 4*t/(1-t) + t*t + Fraction(1, 2**42) < EPSILON
    print(f"verified {len(composite)} composite witnesses and {visited} states")
    print(f"oversize={oversized}, deficit={deficient}, max_processed={largest}, epsilon={EPSILON}")


def main():
    parser = ArgumentParser()
    parser.add_argument("certificate")
    args = parser.parse_args()
    with open(args.certificate, encoding="utf-8") as stream:
        verify(json.load(stream))


if __name__ == "__main__":
    main()
