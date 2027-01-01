# Two descending chain conditions from prime absorbance

In a commutative ring with $1\ne0$ and prime absorbance, each descending chain of prime ideals stabilizes. Each descending chain of **finitely generated radical ideals** also stabilizes. The latter condition concerns ideals that themselves are both finitely generated and radical; it is not a statement about arbitrary ideals.

A descending chain $I_1\supseteq I_2\supseteq\cdots$ of ideals stabilizes if there is an $N$ with $I_n=I_N$ for every $n\ge N$. An ideal is radical if it equals its radical.

## Depends on

- [Prime absorbance for arbitrary families](absorbing-prime-intersections.md)
- [Radical of an ideal](../../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Prime ideal of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [The radical of an ideal is the intersection of the prime ideals containing it](../../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)
- [Zorn's lemma](../../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md): a maximal radical ideal that contains no ideal of the chain.

## Informally uses

- [Noetherianity of the inverse topology detects prime absorbance](noetherianity-of-the-inverse-topology-detects-prime-absorbance.md), for a proof by chains of open and closed sets in the flat topology.

## Proof sketch

The source's proof (§4, Corollary 4.3, p. 7) uses the flat topology. Write $V(I)$ for the set of the primes that contain $I$ and $\Lambda(\mathfrak p)$ for the set of the primes contained in $\mathfrak p$. A descending chain of primes gives a descending chain of flat-closed sets $\Lambda(\mathfrak p)$. In the second case the sets $V(I)$ form an ascending chain of flat opens by finite generation. Recover equality of the ideals from equality of the sets using radicality. Identify $\Lambda(\mathfrak p)$ with the closure of $\{\mathfrak p\}$ in the flat topology.

## Sources

- A. Tarizadeh and J. Chen, [*Avoidance and absorbance*](https://arxiv.org/pdf/2006.12332v1), arXiv:2006.12332v1 (22 June 2020), §4, Corollary 4.3 and both parts of its proof, p. 7. Published in *Journal of Algebra* 582 (2021), 88–99.
