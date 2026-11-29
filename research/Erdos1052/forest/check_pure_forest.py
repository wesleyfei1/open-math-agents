"""Exact prefix search for ordinary prime forests with abundance 2."""

from argparse import ArgumentParser
from array import array
from bisect import bisect_right
from functools import cache
import json
from math import isqrt


SCALE = 10**15


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def smallest_factors(limit):
    factors = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for n in range(p*p, limit + 1, p):
                if factors[n] == n:
                    factors[n] = p
    return factors


def locally_possible(limit, factors):
    """Prime to children map, after checking each downward closure separately."""
    children = {}
    predecessors = {}
    for p in range(3, limit + 1, 2):
        if factors[p] != p:
            continue
        m = p+1
        m //= m & -m
        child = []
        new_predecessors = {}
        while m > 1:
            q = factors[m]
            m //= q
            if m % q == 0 or q not in children:
                break
            arm = predecessors[q]
            if any(target in new_predecessors and new_predecessors[target] != donor
                   for target, donor in arm.items()):
                break
            new_predecessors.update(arm)
            if q in new_predecessors and new_predecessors[q] != p:
                break
            new_predecessors[q] = p
            child.append(q)
        else:
            children[p] = tuple(child)
            predecessors[p] = new_predecessors
    return children


class ForestSearch:
    def __init__(self, cutoff, precompute):
        assert 3 <= cutoff <= precompute
        self.cutoff = cutoff
        self.precompute = precompute
        factors = smallest_factors(max(precompute+1, 2**20))
        self.children = locally_possible(precompute, factors)
        self.prefix = tuple(p for p in self.children if p <= cutoff)
        self.bits = {p: 1 << i for i, p in enumerate(self.prefix)}
        self.requirements = {
            p: sum(self.bits[q] for q in self.children[p]) for p in self.prefix
        }
        self.boundary = {bit: [] for bit in self.bits.values()}
        for p, children in self.children.items():
            if not children or any(q not in self.bits for q in children):
                continue
            mask = sum(self.bits[q] for q in children)
            weight = ceil_div(2*SCALE, (p+1)*len(children))
            for q in children:
                self.boundary[self.bits[q]].append((p, mask, weight))
        self.boundary_keys = {
            bit: tuple(p for p, _, _ in options)
            for bit, options in self.boundary.items()
        }
        self.mersenne = [
            2**e-1 for e in range(2, 21)
            if factors[2**e-1] == 2**e-1
        ]
        self.mersenne_unknown = ceil_div(8*SCALE, 3*2**21)
        self.boundary_unknown = ceil_div(2*SCALE, precompute+1)
        self.steps = self.low = self.high = self.leaf_count = 0
        self.examples = []

    def outer_deficit(self, processed, free):
        bound = self.mersenne_unknown
        all_free = free
        for p in self.mersenne:
            if p > processed:
                bound += ceil_div(2*SCALE, p+1)
        while free:
            bit = free & -free
            free ^= bit
            options = self.boundary[bit]
            start = bisect_right(self.boundary_keys[bit], processed)
            maximum = self.boundary_unknown
            for p, mask, weight in options[start:]:
                if ceil_div(2*SCALE, p+1) <= maximum:
                    break
                if mask & all_free == mask:
                    maximum = max(maximum, weight)
            bound += maximum
        return bound

    def run(self):
        selected = []
        prefix = self.prefix

        def search(i, free, lower, upper):
            self.steps += 1
            if lower > 2*SCALE:
                self.high += 1
                return
            processed = prefix[i-1] if i < len(prefix) else self.cutoff
            if 2*SCALE-upper > 2*self.outer_deficit(processed, free):
                self.low += 1
                return
            while i < len(prefix) and self.requirements[prefix[i]] & free != self.requirements[prefix[i]]:
                i += 1
            if i == len(prefix):
                if processed < self.cutoff and 2*SCALE-upper > 2*self.outer_deficit(self.cutoff, free):
                    self.low += 1
                    return
                self.leaf_count += 1
                if len(self.examples) < 10:
                    self.examples.append((tuple(selected), lower, upper, self.outer_deficit(self.cutoff, free)))
                return
            p = prefix[i]
            need = self.requirements[p]
            search(i+1, free, lower, upper)
            selected.append(p)
            search(i+1, (free ^ need) | self.bits[p],
                   lower*(p+1)//p, ceil_div(upper*(p+1), p))
            selected.pop()

        assert prefix[0] == 3
        selected.append(3)
        search(1, self.bits[3], SCALE*4//3, ceil_div(SCALE*4, 3))
        return self.leaf_count == 0


def composite_witness(n):
    """Reject only below two or with a checkable compositeness witness."""
    if n < 2:
        return "unit", 0
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in bases:
        if n % p == 0:
            return None if n == p else ("factor", p)
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for base in bases:
        x = pow(base, d, n)
        if x in (1, n-1):
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return "strong", base
    return None


class DynamicForestSearch:
    """Generate only leaves compatible with the current free primes."""
    def __init__(self, cutoff, bound_limit, require_three=True):
        assert 3 <= cutoff <= bound_limit
        self.cutoff = cutoff
        self.bound_limit = bound_limit
        self.require_three = require_three
        self.scale = 10**(len(str(bound_limit))+15)
        self.unknown = ceil_div(2*self.scale, bound_limit+1)
        self.steps = self.low = self.high = self.leaf_count = 0
        self.examples = []
        self.smallest_gap = self.smallest_overshoot = None
        self.max_processed = 0
        self.witnesses = {}

        exponent = (bound_limit+1).bit_length()
        if exponent % 2 == 0 and exponent > 2:
            exponent += 1
        self.mersenne_unknown = ceil_div(8*self.scale, 3*2**exponent)

    @cache
    def candidates(self, product):
        result = []
        v = 2*product
        while v-1 <= self.bound_limit:
            p = v-1
            witness = composite_witness(p)
            if witness is None:
                result.append(p)
            elif p >= 3:
                self.witnesses[p] = witness
            v *= 2
        return tuple(result)

    def next_and_outer_deficit(self, processed, free):
        mersennes = self.candidates(1)
        start = bisect_right(mersennes, processed)
        least, selected = (mersennes[start], ()) if start < len(mersennes) else (None, ())
        bound = self.mersenne_unknown + sum(
            ceil_div(2*self.scale, p+1) for p in mersennes[start:]
        )
        weights = [self.unknown] * len(free)

        def subsets(i, product, inds):
            nonlocal least, selected
            if i == len(free):
                if not inds:
                    return
                options = self.candidates(product)
                j = bisect_right(options, processed)
                if j == len(options):
                    return
                p = options[j]
                if least is None or p < least:
                    least, selected = p, inds
                weight = ceil_div(2*self.scale, (p+1)*len(inds))
                for k in inds:
                    weights[k] = max(weights[k], weight)
                return
            subsets(i+1, product, inds)
            if 2*product*free[i]-1 <= self.bound_limit:
                subsets(i+1, product*free[i], (*inds, i))

        subsets(0, 1, ())
        return least, selected, bound + sum(weights)

    def run(self):
        selected_prefix = [3] if self.require_three else []
        scale = self.scale

        def search(processed, free, lower, upper):
            self.steps += 1
            self.max_processed = max(self.max_processed, processed)
            if lower > 2*scale:
                self.high += 1
                gap = lower-2*scale
                self.smallest_overshoot = (
                    min(self.smallest_overshoot, gap) if self.smallest_overshoot else gap
                )
                return
            p, children, tail = self.next_and_outer_deficit(processed, free)
            if 2*scale-upper > 2*tail:
                self.low += 1
                gap = 2*scale-upper-2*tail
                self.smallest_gap = min(self.smallest_gap, gap) if self.smallest_gap else gap
                return
            if p is None or p > self.cutoff:
                self.leaf_count += 1
                if len(self.examples) < 10:
                    self.examples.append((tuple(selected_prefix), lower, upper, tail))
                return
            search(p, free, lower, upper)
            selected_prefix.append(p)
            # Every small child is consumed by this prime. The new prime is free.
            updated = tuple(q for i, q in enumerate(free) if i not in children) + (p,)
            search(p, updated, lower*(p+1)//p, ceil_div(upper*(p+1), p))
            selected_prefix.pop()

        if self.require_three:
            search(3, (3,), scale*4//3, ceil_div(scale*4, 3))
        else:
            search(2, (), scale, scale)
        return self.leaf_count == 0

    def write_certificate(self, path):
        assert self.leaf_count == 0
        with open(path, "w", encoding="utf-8") as stream:
            stream.write('{"cutoff":')
            stream.write(str(self.cutoff))
            stream.write(',"bound_limit":')
            stream.write(str(self.bound_limit))
            stream.write(',"require_three":')
            stream.write(json.dumps(self.require_three))
            stream.write(',"witnesses":[\n')
            rows = sorted(self.witnesses.items())
            for i, (n, (kind, value)) in enumerate(rows):
                stream.write(json.dumps((n, kind, value), separators=(",", ":")))
                stream.write(",\n" if i+1 < len(rows) else "\n")
            stream.write("]}\n")


def main():
    parser = ArgumentParser()
    parser.add_argument("cutoff", type=int)
    parser.add_argument("--precompute", type=int, default=1_000_000)
    parser.add_argument("--dynamic-bound", type=int)
    parser.add_argument("--three-optional", action="store_true")
    parser.add_argument("--certificate")
    args = parser.parse_args()
    if args.dynamic_bound:
        search = DynamicForestSearch(args.cutoff, args.dynamic_bound, not args.three_optional)
    else:
        assert not args.three_optional and not args.certificate
        search = ForestSearch(args.cutoff, args.precompute)
    excluded = search.run()
    print(f"cutoff={args.cutoff}, nodes={search.steps}, oversized={search.high}, insufficient={search.low}, "
          f"survivors={search.leaf_count}, excluded={excluded}")
    if getattr(search, "smallest_gap", None) is not None:
        print(f"smallest positive deficit margin at scale {search.scale}: {search.smallest_gap}")
        print(f"smallest positive overshoot at that scale: {search.smallest_overshoot}")
        print(f"largest decided prime: {search.max_processed}, composite witnesses: {len(search.witnesses)}")
    if args.certificate:
        search.write_certificate(args.certificate)
    for prefix, lower, upper, tail in search.examples:
        print(prefix, lower, upper, tail)


if __name__ == "__main__":
    main()
