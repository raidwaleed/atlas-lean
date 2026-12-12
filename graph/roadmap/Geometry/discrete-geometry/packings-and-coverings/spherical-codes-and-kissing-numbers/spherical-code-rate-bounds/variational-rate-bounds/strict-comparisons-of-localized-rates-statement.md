# Strict comparisons of localized spherical code rates, as a statement

This is the statement that, for every $0<s<1$,

$$L_*^{\rm loc}(s)<L_1^{\rm loc}(s)<L_{\rm row}^{\rm loc}(s)<L_0^{\rm loc}(s)=L_{\rm clsl}^{\rm loc}(s).$$

The last comparison is equality with the classical localized rate, not a strict inequality. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as Corollary 1.3 (p. 31; version of 6 August 2026), where the localized rates are written $\overline\kappa$ and $\overline\kappa_0=B_{\rm KL}$; the form stated here is a claimed statement of OpenAI's formal development accompanying that work (not read; unverified). The source is a preprint; no published version is listed.

The bound these results are compared with is Kabatianskii and Levenshtein's of 1978, which the chapter writes $B_{\rm KL}$ (p. 30). Cohn and Zhao state that "the current best upper bound in all sufficiently high dimensions is due to Kabatiansky and Levenshtein in 1978" for sphere packing, and that they "revisit their argument and improve their bound by a constant factor" (*Duke Mathematical Journal*, 2014, abstract).

## Depends on

- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [The localized hierarchy rate is strictly below the level-one localized rate, as a statement](localized-hierarchy-rate-below-level-one.md)
- [Level one strictly improves the localized one-row rate, as a statement](level-one-below-localized-row-rate.md)
- [The localized one-row rate is strictly below the classical localized rate, as a statement](localized-row-rate-below-classical.md)
- [Level zero is the classical localized rate, as a statement](level-zero-is-the-classical-localized-rate.md)

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2 (version of 6 August 2026; a preprint): Corollary 1.3, p. 31 (not read; unverified).
- H. Cohn and Y. Zhao, ["Sphere packing bounds via spherical codes"](https://arxiv.org/abs/1212.5966), *Duke Mathematical Journal* 163 (2014), 1965–2002: abstract, read 9 December 2026.
- OpenAI, formal development accompanying *Ten Advances in Mathematics and Theoretical Computer Science*: claimed statement of the form above (not read; unverified).
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
