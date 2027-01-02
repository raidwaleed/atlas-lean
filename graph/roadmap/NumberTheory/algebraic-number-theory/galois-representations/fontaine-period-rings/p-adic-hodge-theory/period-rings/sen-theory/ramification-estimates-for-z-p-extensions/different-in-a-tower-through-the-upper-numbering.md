# The different in a tower through the upper numbering

Let $L \supseteq M \supseteq K$ be local fields (complete discretely valued fields whose residue fields are perfect of characteristic $p > 0$) such that $L/K$ and $M/K$ are finite Galois extensions, and let $v_K$ be the valuation of $L$ extending the normalized valuation of $K$. With the [different](../../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/README.md) $\mathfrak{D}_{L/M}$ and the ramification groups in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md),

$$v_K(\mathfrak{D}_{L/M}) = \int_{-1}^{\infty} \left( \frac{1}{|\operatorname{Gal}(M/K)^v|} - \frac{1}{|\operatorname{Gal}(L/K)^v|} \right) dv. \qquad (1.55)$$

## Proof sketch

The proof applies (1.54), [the different through the ramification groups](../../../../../../../../RingTheory/ramification/decomposition-and-inertia-groups/different-ramification-properties-of-sep.md), to $L/K$ and to $M/K$ and uses the transitivity of the different, $\mathfrak{D}_{L/K} = \mathfrak{D}_{L/M}\,\mathfrak{D}_{M/K}$ (Fontaine–Ouyang, Corollary 1.78).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.5, Corollary 1.78, p. 31; Corollary 1.83 ((1.55)) with its proof, p. 32.
