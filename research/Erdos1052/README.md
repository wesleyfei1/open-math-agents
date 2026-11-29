# Progress on Erdős 1052

The open target is finiteness of all unitary perfect numbers. Write $a=v_2(n)$. An ordinary prime here is an odd prime whose exponent in $n$ equals one. The other odd prime factors may have arbitrary exponents and multiplicities.

| Lean endpoint | Hypotheses and conclusion |
|---|---|
| `Erdos1052Four.four_case_of_at_most_four` | For $a\ge10$ and at most four ordinary primes, their set is exactly $\{3,5,7,13\}$, $4\mid a$, $v_{11}(n)=2$, and $v_{61}(n)\ge2$. The remaining $4\mid a$ case is open. |
| `Erdos1052Five.ordinary_eq_five` | For $a\ge10$ and exactly five ordinary primes, they are $\{3,5,7,13,q\}$ with $q\ge67$, or $\{3,5,7,19,37\}$. |
| `Erdos1052Accumulation.many_power_saving_components` | For every $M$ there are $d\ge2$ and $A$ such that if $a\ge A$, more than $M$ odd components $x=p^{v_p(n)}$ satisfy $x^d\le(a+1)^{d-1}$. |
| `many_bounded_ordinary`, `many_bounded_repeated` | Given $K,M$, a fixed interval contains more than $M$ ordinary bases for all sufficiently large $a$ if there are at most $K$ repeated odd bases. With at most $K$ ordinary bases, a fixed interval contains more than $M$ entire repeated odd prime powers. Both endpoints are in `Erdos1052Accumulation`. |
| `Erdos1052Extension.no_five_extensions` | A solution cannot be extended five times in succession by increasing $a$, keeping the old odd components and adjoining exactly one fresh, coprime odd prime power each time. |
| `Erdos1052Ray.PrimeRay.irrational_abundance_limit` | For an infinite increasing ray of odd primes $p_{i+1}+1=2^{s_i}p_i$, $s_i>0$, the product of $1+1/p_i$ over the positive indices has an irrational limit. The structure of all possible limiting forests remains open. |

These files use the Left to Solve pinned Lean 4.33.1 environment and the merged OMA reductions named in their import headers. From the upstream checkout with those reduction modules built, the following order checks all sources. Set `src` to this directory and `OMA_FC` to the prepared formal-conjectures checkout.

```bash
out=$(mktemp -d)
cd "$OMA_FC"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in AbundanceGap Tightness Accumulation PowerSaving Extensions PurePrimeRay FourExclusion Five FourSmall ResidueHead ResidueTail ResidueNumerics ResidueExclusion ResidueResult FourResult
  do
    lean --root="$2" -o "$1/$module.olean" "$2/$module.lean"
  done
' check "$out" "$src"
```

`ResidueNumerics.lean` contains finite integer comparisons checked by kernel reduction. It takes several minutes. Each principal endpoint prints its axioms for inspection.
