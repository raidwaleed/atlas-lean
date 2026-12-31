# Univariate polynomial rings over reduced indecomposable rings have undecidable theories

Let $S=R[X]$, where $R$ is a commutative ring with identity, $0\ne 1$, no nonzero nilpotents and no idempotents other than $0,1$. Use the first-order language $(0,1,+,\cdot)$ with equality, without a name for $X$. Write $B_p=\{t\in S:\beta(t,p)\}$ for the [logical powers](logical-powers-of-the-indeterminate-over-a-reduced-connected-ring.md) at $p\in S$.

On $B_p$ use $1_S,p$ as the proposed zero and one, ring multiplication as addition and $\exists z\in S\;(v+z=1+uz)$ as the relation $u\mid_p v$. For multiplication use the following fixed formula in addition and divisibility, interpreted on $B_p$. In this formula only, $+$, $1$ and $\mid$ denote the proposed arithmetic operations, constant and relation.

- $L(a,r)$ says that $a$ and $a+1$ divide $r$ and that $r$ divides every common multiple of $a$ and $a+1$.
- $\operatorname{Sq}(a,s)$ means $L(a,s+a)$.
- $M(a,b,c)$ means that there exist $s,t,u$ with $\operatorname{Sq}(a,s)$, $\operatorname{Sq}(b,t)$, $\operatorname{Sq}(a+b,u)$ and $u=s+t+c+c$.

Let $G(p)$ say that $p\nmid 1_S$ and $\forall u\in S\;(pu=0\to u=0)$, that $1_S,p\in B_p$, and that these constants, addition and the multiplication graph $M$ give a commutative semiring on $B_p$. This includes closure of addition and existence of exactly one product in $B_p$ for every pair. All arithmetic quantifiers are restricted to $B_p$. At $p=X$ the guard holds and $j\mapsto X^j$ is a semiring isomorphism from the ordinary natural numbers to this fiber. No such isomorphism is assumed for other parameters.

For any $k\ge 0$ and polynomials $P,Q$ in $k$ variables with natural coefficients, the equation $P=Q$ has a solution in $\mathbb N^k$, with $\mathbb N=\{0,1,\ldots\}$, if and only if

$$
S\models\forall p\;\big(G(p)\to\exists\bar x\in B_p^k\;P(\bar x)=Q(\bar x)\big),
$$

where the equation uses the semiring operations just specified and $k=0$ means equality of constants. Each coefficient $n$ denotes the sum of $n$ copies of $p$ under semiring addition, with empty sum $1_S$. This is a computable translation to parameter-free ring sentences, independent of $R$. Consequently the complete theory of $S$ is undecidable in every characteristic. Use effective finite syntax codes with computable encoding, recognition and decoding. For the zero ring the theory is decidable.

## Depends on

- [Commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), for the input equation.
- [Logical powers of the indeterminate](logical-powers-of-the-indeterminate-over-a-reduced-connected-ring.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by a single-tape machine](../../../TheoryOfComputation/turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/single-tape-decidable.md)

## Proof depends on

- [Multiplication from addition and divisibility](../../../Logic/model-theory/undecidable-theories/expansions-of-presburger-arithmetic/natural-numbers-with-addition-and-divisibility.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting set is recognizable](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-halting-set.md) and [halting at a fixed input is undecidable](../../../TheoryOfComputation/equivalence-of-models/single-tape-machines-decide-the-recursive-predic/not-single-tape-decidable-halting.md).
- [Undecidability of the simpler Hilbert's tenth problem](../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem-is-undecidable.md), an alternative starting point.
- [Equivalence of single-tape and multi-stack decidability](../../../TheoryOfComputation/equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-decidable-iff-tm2-decidable.md)

## Expansion

Separate the arithmetic of the fiber at $X$ from what is required of the other fibers. The translation here concerns solvability of equations, not arbitrary sentences of [true arithmetic](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/theory-of-the-natural-numbers-is-undecidable.md). The [uniform definition of the prime subring](one-formula-for-the-positive-integer-multiples-and-prime-subring.md) is a separate result.

## Remarks

The source's claims beyond the statement above. The argument with a definable nonempty family of regular nonunits whose powers represent arithmetic translates arbitrary arithmetic sentences (Barone, Caro and Naziazeno, Theorem 6.1 in arXiv:1703.08266v7) (not read; unverified). The full reduced-case translation used for [arbitrary indecomposable coefficient rings](indecomposable-polynomial-rings-are-undecidable.md) takes all sentences of the positive integers with addition and divisibility to ring sentences, uniformly in every characteristic (Barone, Caro-Montoya and Naziazeno, Theorem 3.3 in arXiv:2304.02165v2) (not read; unverified).

## Sources

The reduction by the semiring condition $G$ is derived here. The following credits concern the undecidability conclusion and its historical context.

- Marco Barone, Nicolás Caro and Eudes Naziazeno, *Uniform definability of integers in reduced indecomposable polynomial rings*, The Journal of Symbolic Logic 85 (2020), no. 4, 1376–1402, https://doi.org/10.1017/jsl.2020.50; longer manuscript arXiv:1703.08266v7, *Interpretability and uniform definability of integers, and undecidability of reduced indecomposable polynomial rings*, Section 2 and Theorem 6.1 (not read; unverified).
- Marco Barone, Nicolás Caro-Montoya and Eudes Naziazeno, *Undecidability of indecomposable polynomial rings*, Archive for Mathematical Logic 64 (2025), no. 1–2, 185–203, https://doi.org/10.1007/s00153-024-00936-3; arXiv:2304.02165v2, Theorem 3.3 (not read; unverified).
- Raphael M. Robinson, *Undecidable rings*, Transactions of the American Mathematical Society 70 (1951), 137–159, https://doi.org/10.2307/1990529, for the integral-domain case as cited by Barone, Caro-Montoya and Naziazeno (not read; unverified).
