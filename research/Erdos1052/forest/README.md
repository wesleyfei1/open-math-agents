# A uniform lower bound on repeated-prime reciprocal mass

For a unitary perfect number $n$, write $a=v_2(n)$ and let $R$ consist of the odd prime bases of exponent at least two. If $a\ge42$, then
$$
\sum_{r\in R}\frac1r>10^{-13}.
$$
The finite part of the proof is independently verified by [verify_pure_forest.py](verify_pure_forest.py) against [pure_forest_certificate.json](pure_forest_certificate.json). The proof of the finite bound and its applicability to unitary perfect numbers follow below.

## Reproduction

```sh
folder=research/Erdos1052/forest
python3 -B "$folder/verify_pure_forest.py" "$folder/pure_forest_certificate.json"
sha256sum "$folder/pure_forest_certificate.json" "$folder/verify_pure_forest.py"
```

The checker verifies 5,895 explicit composite witnesses and 249 states. Of the terminal states, 33 have head product above two and 92 have a deficit margin of at least $10^{-12}$. The largest decided prime is 5,091,590,143. The certificate cutoff is $10^{12}$ and the boundary enumeration limit is $10^{14}$. The proof covers both choices for membership of 3.

The second certificate, [pure_forest_divisors.json](pure_forest_divisors.json), uses 2,650 positive proper divisors, and the same checker visits the same 249 states. The Lean computation first tries eleven small divisors and then consults a compact table for the remaining entries and the slightly larger all-exponent geometric tail $2^{-45}$.

The original certificate SHA-256 is `321020b6fa0955c17f3795ed4970b1f9799f9d2f2cc4e734173958a978667853`. The checker SHA-256 is `62e5c72682eefa4c0f6e5fad79973d6558933b712a4f84af3df7d48b248f133c`. The [search generator](check_pure_forest.py) produces the same certificate with inputs `1000000000000 --dynamic-bound 100000000000000 --three-optional --certificate PATH`. In the independent checker Python's rational arithmetic is exact. Every excluded integer has a nontrivial divisor or a strong compositeness witness. Integers without a witness are allowed as possible primes, which only enlarges the set of paths tested.

## Finite ordinary prefixes

Assume $t=\sum_{r\in R}1/r\le10^{-13}$. Every repeated odd prime exceeds $10^{12}$. For any processed threshold $B\le10^{12}$, every odd prime divisor of the successor $p+1$ of an ordinary prime $p\le B$ is smaller than $p$, divides $n$, and is ordinary. It occurs in $p+1$ to exponent one and can occur in the successor of at most one ordinary prime. This follows by taking its valuation in $\prod_{q^e\parallel n}(q^e+1)=2n$.

Thus the ordinary primes through $B$ form a finite downward-closed forest. The selected primes which have received no edge from another selected prime form a free set $F$. The next selected prime, if it is at most the cutoff, has the form
$$
p=2^s\prod_{q\in C}q-1,\qquad s\ge1,\quad C\subseteq F.
$$
Consequently the search can advance to the smallest candidate above $B$ which has no composite witness. At that candidate it checks the branches with and without membership. Including it consumes its children in $C$ and adds it as a free prime. If more than one subset produces the same earliest candidate, the checker includes each available option.

At a state write $H$ for the product of $1+1/p$ over selected primes. An overshoot $H>2$ excludes the state by the unitary product identity. For a deficit check the certificate uses an upper bound $M(B,F)$ on the loss of the reciprocal product contributed by the outer chains whose initial primes have no repeated children. Every such prune satisfies
$$
1-H/2-M(B,F)\ge 10^{-12}.
$$

## Outer chains and the pure bound

Among the ordinary primes greater than $B$, direct an edge from each prime $p$ with any ordinary child greater than $B$ to one such child. Each prime has at most one incoming edge because its valuation is one. Each directed edge decreases the prime, so these chosen edges partition the outer ordinary set into chains. The smallest prime $l$ in a chain has no ordinary child greater than $B$.

For a chain $l=p_0<p_1<\dots<p_j$, the inequalities $p_i+1\ge2p_{i-1}$ imply $p_i\ge 1+2^i(l-1)$. Each reciprocal factor $p_i/(p_i+1)$ increases with $p_i$. Replacing $p_i$ by the lower bound telescopes, so
$$
\prod_{i=0}^{j}\frac{p_i}{p_i+1}
\ge\frac{1+2^j(l-1)}{2^j(l+1)}\ge1-\frac{2}{l+1}.
$$
The deficit of the product over all chains is at most the sum of these chain deficits.

If the initial prime $l$ has no repeated child, its odd children are a subset $C\subseteq F$. When $C$ is nonempty, divide its deficit bound $2/(l+1)$ equally over its children. For each $q\in F$, the checker takes the maximum such share among possible child sets containing $q$, with a default bound $2/(10^{14}+1)$ for unenumerated large primes. For a fixed $C$ the first non-rejected candidate greater than $B$ gives the largest possible share. Distinct chains use disjoint subsets of $F$, so summing those per-child maxima covers all these chains.

An empty child set gives a Mersenne prime $l=2^s-1$. All such possibilities up to the enumeration limit are charged in full. The exponent $s>2$ of any larger Mersenne prime is odd, because a composite exponent yields a proper factor of $2^s-1$. For the first possible odd exponent $s_0$ beyond the limit, summing the geometric series $2\sum_{j\ge0}2^{-(s_0+2j)}$ gives the remaining bound $8/(3\cdot2^{s_0})$. The ordinary-charge sum and Mersenne bound are $M(B,F)$.

## Transfer to finite unitary perfect numbers

The other initial primes $l$ have at least one repeated child. Their successors are distinct integers of the form $2^s\prod_{q\in C}q\prod_{r\in R}r^{k_r}$, where $s\ge1$, $C\subseteq F$, all $k_r\ge0$, and at least one $k_r>0$. Sum over all such possibilities, ignoring primality and valuation budgets. The sum of reciprocal powers of two is one. The sum of reciprocal squarefree products from $F$ is $\prod_{q\in F}(1+1/q)\le2$, by unitary perfection. Since $\prod_{r\in R}(1-1/r)\ge1-t$, the total chain-deficit bound for these contaminated initial primes is at most
$$
2\cdot 2\left(\prod_{r\in R}(1-1/r)^{-1}-1\right)\le\frac{4t}{1-t}.
$$

The product identity makes the reciprocal product over all components outside the prefix equal $H/2$. The binary and repeated components add at most
$$
\frac{1}{2^a+1}+\sum_{r\in R}\frac{1}{r^{v_r(n)}+1}\le2^{-a}+t^2
$$
to the reciprocal deficit. Therefore every actual prefix satisfies
$$
1-H/2\le M(B,F)+\frac{4t}{1-t}+t^2+2^{-a}.
$$
For $t\le10^{-13}$ and $a\ge42$ the last three terms sum to less than $10^{-12}$, which the independent checker also verifies. The exact branch tree has no remaining state. This proves the stated uniform lower bound and rules out a sequence with $a\to\infty$ and $t\to0$.


The canonical Lean data are reproducible from the proper-divisor certificate with the following commands from this directory.

```sh
python3 -B generate_pure_lean.py pure_forest_divisors.json divisors > /tmp/PureDivisors.lean
python3 -B generate_pure_lean.py pure_forest_divisors.json tree > /tmp/PureNumerics.lean
cmp /tmp/PureDivisors.lean ../PureDivisors.lean
cmp /tmp/PureNumerics.lean ../PureNumerics.lean
```
