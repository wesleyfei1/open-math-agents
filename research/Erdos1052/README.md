# Progress on Erdős 1052

The open target is finiteness of all unitary perfect numbers. Write $a=v_2(n)$. An ordinary prime here is an odd prime whose exponent in $n$ equals one. The other odd prime factors may have arbitrary exponents and multiplicities.

| Lean endpoint | Hypotheses and conclusion |
|---|---|
| `Erdos1052Polylog.repeated_mass_in_polylog` | There is an absolute integer $D$ such that, for $a\ge42$, repeated odd primes $r\le (1+\lfloor\log_2(a+3)\rfloor)^D$ contribute reciprocal mass greater than $10^{-15}$. |
| `Erdos1052ForestTransfer.repeated_mass_in_every_power` | For each integer $d\ge1$ and all sufficiently large $a$, the reciprocals of **repeated** odd prime bases satisfying $r^d\le a+1$ sum to more than $10^{-15}$. The exponent threshold can depend on $d$. |
| `Erdos1052ForestTransfer.repeat_mass_gt` | For every $a\ge42$, the reciprocals of the repeated odd prime bases sum to more than $10^{-13}$. Only finitely many unitary perfect numbers violate this bound. If there are at most $K$ repeated bases, one is smaller than $10^{13}K$. |
| `Erdos1052LeafWeights.four_le_repeated_card_of_three_not_dvd` | If $3\nmid n$, at least four distinct odd primes repeat. Their reciprocal sum is greater than $1/6$. Removing any two leaves a sum greater than $1/512$. |
| `Erdos1052CoreSaturation.no_core_1125`, `no_core_7225` | There is no completion whose repeated odd prime powers are exactly $3^2,5^3$ or exactly $5^2,17^2$. The binary exponent and the simple odd factors may vary. |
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


## Repeated odd prime bases

The uniform bound holds whether or not 3 divides the number, without a cap on the number of simple or repeated factors. A finite tree covers both possibilities at 3. Of its 249 nodes, 33 terminal nodes have a product already exceeding two and 92 leave a uniform deficit after all possible ordinary continuations. The Lean transfer charges the residual loss to the binary factor and to shifted factors containing a repeated prime. [Mathematical proof and independent exact checker](forest/README.md)

Use the same Lean command as above for these additional modules, in this order.

```text
SmoothLeafLoss  SmoothLeaves  LeafWeights  PureArithmetic  PrimeWheel  PrimeAPAnnulus
MixedLeaves  OmitThree  SingleLeaf  OutsidePrefix  PureTree  PureMersenneTail  PureDivisors
OmitThreeTwoRepeats  AdditionalRepeatMass  PairHead  ForestTransfer  PurePrefixBridge
TwoBaseBounds  ActualMixedLoss  MassConsequences  ForcedMixed  SparseShiftAnnulus
OmitThreeThreeRepeats  PureTransfer  PureNumerics  SubpowerMass
UniformRepeat  SubpowerResult
```

PureNumerics checks all 216 numerical deficit or pivot decisions by kernel reduction. The full tree takes around three minutes with the two-level divisor lookup. UniformRepeat applies it to the definition of unitary perfection.

The subpower theorem uses arithmetic progressions in an interval from $X$ to $X^d$. If the repeated primes below $X$ have small reciprocal sum, there are many primes $q$ beyond the fixed prefix which cannot divide any relevant $p+1$. Hence the possible $p$ occupy a small fraction of the invertible residue classes modulo the product of these $q$. Mathlib’s pole decomposition for the von Mangoldt series in an arithmetic progression gives a reciprocal-sum bound for each class. This contradicts the positive sum forced by the finite tree. The threshold for a given $d$ need not be effective in this proof.

## A polylogarithmic cutoff

Every solution with $a\ge42$ has more than $10^{-15}$ of its repeated-prime reciprocal mass below a single fixed power of $1+\lfloor\log_2(a+3)\rfloor$. The proof uses the finite tree to find a set of primes $p$ carrying positive reciprocal mass. Every prime factor of $p+1$ divides the fixed wheel or is a repeated base. In the shell $2^j\le p<2^{j+1}$, Selberg's upper-bound sieve excludes $0$ at every eligible prime and also excludes $-1$ at eligible primes up to $2^l$. The quadratic weights, interval remainders and divisor sum are finite. A lower bound for the divisor sum comes from pairs of coprime squarefree integers in a fixed arithmetic progression. Summing over shells gives a bound proportional to $(1+\log J)/l$ up to $2^J$. An absolute exponent $D$ makes this smaller than the mass forced by the tree.

Use these modules in order after the previous build. The proof constructs a suitable $D$ by existence. It does not give a useful numerical value for the exponent.

```text
RoughCRT  RoughInterval  RoughError  OptimalSelberg  ShellScale  DyadicMass  SelbergDenominator
GridCharge  RoughModel  RoughSieve  RoughDyadic  ActualGrid  DyadicLeafSieve
ShiftedShell  PolylogResult
```

## When 3 is absent and when the repeated part is fixed

When $3\nmid n$, every simple odd prime is $1$ modulo $3$. Along a chain ending at $7$, possible ordinary parents include $13$ and then primes at least $55$. A parent of $13$ is at least $103$. These inequalities improve the weight at the terminal $7$ to $51/64$. For fixed odd part $u$ in $p+1=2^ku$, the residue of $p$ modulo $3$ fixes the parity of $k$. Combining those facts gives the reciprocal-sum bound $1/6$. The four-prime theorem uses two finite comparisons over 260 pairs and 160 triples, each evaluated by the Lean kernel. To reproduce the new checks, build the following after the earlier modules.

```text
ImprovedWeights  TwoAnchorMass  ParityMixed  RobustPairMargin  ThirdRepeatMass
TerminalBox  ThreeBaseBounds  TripleHead  OmitThreeStrongMass  OmitThreeFourRepeats
FiniteLeafForest  BudgetNumerics  BudgetTree  BudgetTransfer  BudgetCheck
FixedCoreGeometry  CoreSaturation  SmallCoreGap  Core1125  Core7225
```

For each of the two fixed repeated parts, the shifts of the prescribed prime powers force specific simple primes and use up valuations. The remaining simple factors cannot achieve the reciprocal product required by unitary perfection. The fixed-core modules include the valuation argument and the final comparisons.
