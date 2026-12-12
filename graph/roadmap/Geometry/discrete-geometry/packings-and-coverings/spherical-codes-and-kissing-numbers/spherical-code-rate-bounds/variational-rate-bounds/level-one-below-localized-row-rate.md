# Level one strictly improves the localized one-row rate, as a statement

This is the statement that, for every $0<s<1$,

$$L_1^{\rm loc}(s)<L_{\rm row}^{\rm loc}(s).$$

The source writes $\kappa_r$ for the level rate $L_r$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page and $\overline\kappa_r$ for its localization $L_r^{\rm loc}$; it writes $\kappa_{\rm row}$ for the one-row rate of its (90) and $\overline\kappa_{\rm row}$ for its cap-optimized version, the $L_{\rm row}^{\rm loc}$ of the [Sidelnikov localization](sidelnikov-localized-rates.md) page, and $H_{\rm sph}$ for $h_S$ and $B_{\rm KL}$ for the classical localized rate $L_{\rm clsl}^{\rm loc}$. Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. The source's $\kappa_r$ takes the infimum under $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5). Likewise its one-row rate $\kappa_{\rm row}$ in (90) takes the infimum under $2\Gamma_{\rm row}\ge s$, which equals the folder's $L_{\rm row}$ (strict constraint): by (11) the numerator $a(1+a)-b(1+b)$ of $\Gamma_{\rm row}$ is strictly decreasing in $b$ and $h_S(a)-h_S(b)$ is continuous, so a weakly feasible $(a,b)$ with $b>0$ is the limit of strictly feasible $(a,b')$ as $b'\uparrow b$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the third relation of the chain at the end of Corollary 1.3, $\overline\kappa_1(s)<\overline\kappa_{\rm row}(s)$ (p. 31), proved there in Lemma 7.4 (p. 62) and recalled in Corollary 7.6 (p. 64; version of 6 August 2026); the form stated here is a claimed statement of OpenAI's formal development accompanying that work (not read; unverified). The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

None.

## Expansion

A proof of this statement is still to be written.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2 (version of 6 August 2026; a preprint): §1.2, Corollary 1.3, p. 31; §7.2, Lemma 7.4 and its proof, pp. 62–63; Proposition 7.3, p. 61 (not read; unverified).
- OpenAI, formal development accompanying *Ten Advances in Mathematics and Theoretical Computer Science*: claimed statement of the form above (not read; unverified).
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
