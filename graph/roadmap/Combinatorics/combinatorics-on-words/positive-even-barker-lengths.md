# Barker sequence conjecture for even lengths

A Barker sequence of length $n\ge1$ is a sequence $h_0,\ldots,h_{n-1}$ of values in $\{-1,1\}$ whose aperiodic autocorrelations satisfy

$$
\left|\sum_{j=0}^{n-k-1}h_jh_{j+k}\right|\le1\qquad(0<k<n),
$$

where the products do not wrap around the ends. Barker sequences of the even lengths $2$ and $4$ exist, for example $(1,-1)$ and $(1,1,-1,1)$, and no even Barker sequence of length greater than $4$ is known. The Barker sequence conjecture asserts that no Barker sequence has length greater than $13$; since the odd lengths are classified, what remains is the even case:

$$
\text{if } n>0 \text{ is even and a Barker sequence of length } n \text{ exists, then } n\in\{2,4\}.
$$

An even Barker sequence longer than $4$ would have length $4u^2$ for an odd integer $u$, and no Barker sequence has a length $n$ with $13<n\le4\times10^{33}$ (Borwein and Mossinghoff, 2014, left one value open; Leung and Schmidt, 2016, excluded it), as stated in the Wikipedia article *Barker code*.

**Status.** Conjectured; open as of the Wikipedia article *Barker code* retrieved on 28 December 2026, which states that the possible existence of an even Barker sequence longer than $4$ remains open.

## Depends on

- Finite sign sequences and aperiodic (non-wrapping) autocorrelation.

## Proof depends on

*Claimed argument (from the cited openai/math material; not read; unverified).*

- [Classification of real circulant Hadamard orders](../../LinearAlgebra/special-matrices/hadamard-and-complex-hadamard-matrices/hadamard-matrices/circulant-hadamard-orders.md) and the cyclic-autocorrelation reduction for even lengths above two.

## Expansion

*Claimed argument (from the cited openai/math material; not read; unverified).*

Use parity and the wraparound identity decomposing a periodic correlation into two aperiodic ones. For $n>2$, first prove $4\mid n$, then use the congruence modulo four and the correlation bound to force off-peak periodic terms to vanish. Build the real circulant Gram matrix and apply the classification.

## Sources

- Wikipedia, *Barker code*, <https://en.wikipedia.org/wiki/Barker_code>, retrieved 28 December 2026, sections *Definition*, *Known Barker codes* and *Barker sequence conjecture* (the definition, the known even lengths, the open even case, the form $4u^2$ and the exclusion bound).
- P. Borwein and M. J. Mossinghoff, *Wieferich pairs and Barker sequences, II*, LMS Journal of Computation and Mathematics 17 (2014) (not read; unverified).
- K. H. Leung and B. Schmidt, *The anti-field-descent method*, Journal of Combinatorial Theory, Series A 139 (2016), 87–131 (not read; unverified).
- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EvenBarker.lean#L21-L24) and [its definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EvenBarker.lean).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
