# Kleene notations map to S-one notations of the same ordinal

Step 1 of an independent proof of the [transfer of S-one hyperarithmetical sets to the O jump hierarchy](s-one-to-o-hyperarithmetical-transfer.md), derived here; the sources below do not state it.

## Remarks

Map each $a\in O$ to an $S_1$ notation $b$ for the same ordinal. At a
limit, the $O$ program is evaluated at all $t$ while the $S_1$ program
reads the finite-ordinal codes $t_O$. The terms at $t_O$ form a cofinal
subsequence because the indices $t_O$ are unbounded; the map must also
translate the subordinate notations.

## Depends on

- [Kleene's system of ordinal notations](kleene-ordinal-notations.md)
- [The S-one presentation of hyperarithmetical codes](s-one-hyperarithmetical-codes.md)

## Proof depends on

- [A computable map from Kleene notations to S-one notations under an s-m-n hypothesis](computable-map-from-kleene-to-s-one-notations.md), which gives the map once its hypothesis is established

## Expansion

The map is stated exactly and proved on the page listed under Proof depends on, under one hypothesis: the s-m-n property of Moschovakis's enumeration $e\mapsto\{e\}$, for every partial computable $F\colon\mathbb N^2\rightharpoonup\mathbb N$ a total computable $g$ with $\{g(c)\}(y)\simeq F(c,y)$. A good expansion gives this property of his enumeration a page; it is the remaining prerequisite.

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), §§2A–2B, for the definition of $S_1$ notations only.
- R. Weisshaar, *Some Results in Computability Theory*, University of Notre Dame doctoral dissertation (2019), [version 1](https://doi.org/10.7274/pr76f19199j), §1.2.2, for the $O$ convention only.
