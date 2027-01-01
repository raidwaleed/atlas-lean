# Asymptotic infimum of rooted Cohn–Elkies quotients, as a statement

This is the statement that, for positive integer $d$ and $A_d=\inf_f Q(f)^{1/d}$ with the infimum over all admissible functions, $A_d/\sqrt d\to 1/\pi$; equivalently, there is a real sequence $e_d\to0$ with $A_d=(1/\pi+e_d)\sqrt d$ for every $d>0$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1: the lower side as (31) in the proof of Theorem 3.8, and the upper side as the radius $R=(1/\pi+o(1))\sqrt d$ produced in Section 4. The two-sided limit and its form for every $d>0$ are claimed statements of OpenAI's formal development accompanying that work (not read; unverified). The source is a preprint; no published version is listed. Lewis proves the limit independently: his radius $r_{\rm CE}(d)$ of the Schwartz Cohn–Elkies program, the infimum of the radii $r$ beyond which an auxiliary function $h$ normalized by $h(0)=\hat h(0)$ is nonpositive, satisfies $r_{\rm CE}(d)/\sqrt d=1/\pi+O(d^{-2/3})$. Dilating an admissible $f$ by $Q(f)^{1/d}$ gives that normalization, so $r_{\rm CE}(d)=A_d$. His paper is also a preprint.

## Depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md)

## Proof depends on

- [Lower side of the rooted Cohn–Elkies limit, as a statement](lower-side-of-the-rooted-quotient-limit.md)
- [Sign-change radius of the constructed Fourier pair, as a statement](sign-change-radius-of-the-constructed-fourier-pair.md), for the upper side $\limsup_d A_d/\sqrt d\le1/\pi$. Lewis's expansion of $r_{\rm CE}(d)$ also gives this side directly.
- The rescaling $F(x)=f_-(Rx)$ of that pair, with $R=R_{\epsilon,d}$, is admissible with $Q(F)=R^d$ (OpenAI's preprint, §4, p. 10 (not read; unverified)).

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): §3, (31) in the proof of Theorem 3.8, p. 10; §4, p. 10, and Theorem 4.1, p. 11 (not read; unverified).
- A. Lewis, [*Soft-edge extremal theory for Fourier sign uncertainty and the Cohn–Elkies bound*](https://hexagonmath.org/2612.00838), preprint (2026): §1, the paragraph on the leading radius, and §5, Corollary 5.9.
- OpenAI, formal development accompanying *Ten Advances in Mathematics and Theoretical Computer Science*: claimed statement of the form above, as the fields `root_before_infimum` and `root_before_infimum_vanishing_error` of `PackingBounds.SharpFullCohnElkiesManuscriptConclusions` in `ComparatorChallenges/A_SpherePacking.lean`, lines 82–95 (not read; unverified).
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
