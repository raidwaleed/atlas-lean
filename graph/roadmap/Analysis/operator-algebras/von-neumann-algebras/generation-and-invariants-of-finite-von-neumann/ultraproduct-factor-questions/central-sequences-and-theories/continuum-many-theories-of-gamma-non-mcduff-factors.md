# Continuum many distinct theories of Gamma non-McDuff factors

Does there exist a family $(N_i)_{i\in I}$ of II$_1$ factors, indexed by a set $I$ of cardinality $2^{\aleph_0}$, such that each $N_i$ has property Gamma and is not McDuff, and for all distinct $i,j\in I$ the factors $N_i$ and $N_j$ are not elementarily equivalent?

For each such pair, some continuous first-order sentence in the language of tracial von Neumann algebras must take different values in $N_i$ and $N_j$. The sentence may depend on the pair.

Use the finite-set definitions of [property Gamma](../property-gamma.md) and [McDuffness](../finite-set-mcduffness.md), with a fixed nonprincipal ultrafilter on $\mathbb N$ for the tracial ultrapowers.

## Literature status

**Question as posed.** This records the second question in Problem 20 without asserting a resolution or continued openness.

## Depends on

- [Tracial ultrapowers and elementary equivalence](../tracial-ultraproduct-conventions.md)
- [Finite-set property Gamma](../property-gamma.md)
- [Finite-set McDuffness](../finite-set-mcduffness.md)
- [The continuum cardinal](../../../../../../SetTheory/cardinal-arithmetic/cardinality-of-the-continuum/the-continuum-cardinal.md)
- [Continuous sentence values on tracial algebras](continuous-sentence-values-on-tracial-algebras.md)
- [Type II$_1$ factors](../traces-quotients-and-corners/type-ii1-factor.md)
- [Tracial von Neumann algebras and the 2-norm](../traces-quotients-and-corners/tracial-algebra.md)
- [Tracial ultraproducts and ultrapowers](../traces-quotients-and-corners/tracial-ultraproduct.md)
- [Ultrafilters](../../../../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)
- [Definition of embeddings of sorts](../../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/embeddings-of-sorts/definition-of-embeddings-of-sorts.md)

## Proof depends on

No solution is assumed. The equivalent formulation below uses:

- [A countable code for a tracial theory](a-countable-code-for-a-tracial-theory.md)
- [A common McDuff defect on a subfamily of continuum size](a-common-mcduff-defect-on-a-subfamily-of-continuum-size.md)
- [Tracial defect criterion for finite-set McDuffness](../finite-set-mcduff-sentence-criterion.md), for the definition of $\sigma'_n$ and the unital convention for copies of the matrix algebra.

## Expansion

Equivalently, can one choose a type $\mathrm{II}_1$ factor $N_s$ for every binary sequence $s\in\{0,1\}^{\mathbb N}$ with all three properties below?

1. For every finite $F\subseteq N_s$ and $\varepsilon>0$ there is a unitary $u\in N_s$ with $\tau_s(u)=0$ and $\|ux-xu\|_2<\varepsilon$ for all $x\in F$.
2. Some finite $F_s\subseteq N_s$ has $W^*(F_s)'\cap N_s^{\mathcal U}$ containing no unital copy of $M_2(\mathbb C)$, with the same fixed ultrafilter $\mathcal U$ throughout.
3. The map $s\mapsto\operatorname{Th}(N_s)$ is injective. Equivalently the codes $C(N_s)$ are pairwise distinct: a rational cut of one sentence separates each pair, with the cut and sentence allowed to depend on that pair.

In condition 2 one may instead require a single pair $n,m\ge1$ with $\sigma'_n(N_s)>1/m$ for every $s$. This is equivalent for the existence question: pass to a subfamily of continuum size and reindex. It is not a claim of a common bound on the original family. The countable code gives an upper bound, not an example attaining it.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 20 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).
- J. Peterson, [On ultraproduct approximations and property (T) factors](https://arxiv.org/abs/2605.16669v2), preprint.

Discovery cross-reference: `AMR-153-0020` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
