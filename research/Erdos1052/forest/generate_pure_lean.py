"""Render ordinary-prefix divisor data and locally checked Lean tree nodes."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import json


MARGIN = Fraction(1, 10**12)
SMALL_DIVISORS = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
BUCKETS = 127
BUCKET_GROUP = 16


def read_data(path):
    data = json.loads(path.read_text())
    divisors = {}
    for n, kind, d in data["witnesses"]:
        assert kind == "factor" and 1 < d < n and n % d == 0
        assert n not in divisors
        divisors[n] = d
    assert data["cutoff"] == 10**12 and data["bound_limit"] == 10**14
    assert not data["require_three"]
    return divisors


def print_divisor_table(divisors):
    print("""import PureArithmetic

/-! Small-divisor tests and explicit proper divisors for the ordinary-prefix computation. -/

namespace Erdos1052Pure

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option linter.style.longLine false

private def buckets : Array (Array (List (ℕ × ℕ))) := #[""")
    buckets = [[] for _ in range(BUCKETS)]
    for p, d in sorted(divisors.items()):
        if not any(q < p and p % q == 0 for q in SMALL_DIVISORS):
            buckets[p % BUCKETS].append(f"({p}, {d})")
    groups = [buckets[i:i+BUCKET_GROUP] for i in range(0, BUCKETS, BUCKET_GROUP)]
    for i, group in enumerate(groups):
        suffix = "," if i+1 < len(groups) else "]"
        print("  #[" + ", ".join("[" + ", ".join(bucket) + "]" for bucket in group) + "]" + suffix)
    trial_divisors = "[" + ", ".join(map(str, SMALL_DIVISORS)) + "]"
    print(f"""
def certificateDivisor (p : ℕ) : ℕ :=
  match {trial_divisors}.find? (fun q => q < p && p % q == 0) with
  | some q => q
  | none =>
    let h := p % {BUCKETS}
    let a := (buckets[h / {BUCKET_GROUP}]?).getD #[]
    ((a[h % {BUCKET_GROUP}]?).getD []).findSome? (fun (q,d) =>
      if q=p then some d else none) |>.getD 0

end Erdos1052Pure""")


def free_text(free):
    return "[" + ", ".join(map(str, free)) + "]"


def rational_text(value):
    if value.denominator == 1:
        return str(value.numerator)
    return f"({value.numerator}/{value.denominator})"


def print_tree(divisors, facts_dir=None):
    print("import PureTree\nimport PureDivisors")
    modules = [f"PureFacts{i}" for i in range(4)] if facts_dir else []
    for module in modules:
        print(f"import {module}")
    print("""
/-! Kernel-checked numeric leaves and splits of the pure-prefix search. -/

namespace Erdos1052Pure

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option linter.style.longLine false
""")
    count = 0
    facts = []

    def checked_fact(name, proposition):
        if not facts_dir:
            return "(by decide +kernel)"
        facts.append(f"theorem {name} : {proposition} := by decide +kernel\n")
        return name

    def enumerate_leaves(product, B):
        for e in range(1, 47):
            p = 2**e * product - 1
            if p > 10**14:
                break
            if p > B and p not in divisors:
                yield p

    def next_and_bound(B, free):
        mersennes = tuple(enumerate_leaves(1, B))
        pivot = min(mersennes, default=10**12+1)
        bound = sum(Fraction(2, p+1) for p in mersennes) + Fraction(1, 2**45)
        charges = {q: Fraction(2, 10**14+1) for q in free}
        for size in range(1, len(free)+1):
            for C in combinations(free, size):
                p = next(enumerate_leaves(prod(C), B), None)
                if p is not None:
                    pivot = min(pivot, p)
                    share = Fraction(2, size*(p+1))
                    for q in C:
                        charges[q] = max(charges[q], share)
        return pivot, bound + sum(charges.values())

    def print_node(B, free, H):
        nonlocal count
        index = count
        count += 1
        name = f"node_{index}"
        statement = f"private theorem {name} : Checked certificateDivisor {B} {free_text(free)} {rational_text(H)} :="
        if H > 2:
            print(statement + "\n  .overshoot (by norm_num)\n")
        else:
            p, cap = next_and_bound(B, free)
            if cap+MARGIN <= 1-H/2:
                obligation = f"outsideCap certificateDivisor {B} {free_text(free)}"
                obligation += f" + margin ≤ 1-({rational_text(H)}:ℚ)/2"
                proof = checked_fact(f"deficit_{name}", obligation)
                print(statement + f"\n  .deficit {proof}\n")
            else:
                assert B < p <= 10**12, (B, p, free, H)
                F1 = tuple(q for q in free if (p+1) % q) + (p,)
                H1 = H*(1+Fraction(1,p))
                skip = print_node(p, free, H)
                take = print_node(p, F1, H1)
                print(statement)
                print(f"  .split {p} {free_text(F1)} {rational_text(H1)}")
                obligation = f"nextCandidate certificateDivisor {B} {free_text(free)} = {p}"
                proof = checked_fact(f"next_{name}", obligation)
                print(f"    (by decide) (by decide +kernel) {proof} (by decide +kernel)")
                print(f"    (by norm_num) {skip} {take}\n")
        return name

    root = print_node(2, (), Fraction(1))
    assert count == 249
    print(f"""theorem checked_certificate : Checked certificateDivisor 2 [] 1 := {root}

#print axioms checked_certificate

end Erdos1052Pure""")
    if facts_dir:
        facts_dir.mkdir(parents=True, exist_ok=True)
        for index, module in enumerate(modules):
            output = facts_dir / f"{module}.lean"
            header = """import PureArithmetic
import PureDivisors

/-! Independent arithmetic checks for one part of the pure-prefix tree. -/

namespace Erdos1052Pure

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option linter.style.longLine false

"""
            output.write_text(header + "\n".join(facts[index::len(modules)]) +
                              "\nend Erdos1052Pure\n", encoding="utf-8")


def main():
    parser = ArgumentParser()
    parser.add_argument("data", type=Path)
    parser.add_argument("kind", choices=("divisors", "tree"))
    parser.add_argument("--facts-dir", type=Path)
    args = parser.parse_args()
    divisors = read_data(args.data)
    if args.kind == "divisors":
        print_divisor_table(divisors)
    else:
        print_tree(divisors, args.facts_dir)


if __name__ == "__main__":
    main()
