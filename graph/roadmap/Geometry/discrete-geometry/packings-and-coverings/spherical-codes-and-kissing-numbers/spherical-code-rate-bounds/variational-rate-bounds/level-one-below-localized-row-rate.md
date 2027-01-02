# Level one strictly improves the localized one-row rate, as a statement

This is the statement that, for every $0<s<1$,

$$L_1^{\rm loc}(s)<L_{\rm row}^{\rm loc}(s).$$

The source writes $\kappa_r$ for the level rate $L_r$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page and $\overline\kappa_r$ for its localization $L_r^{\rm loc}$; it writes $\kappa_{\rm row}$ for the one-row rate of its (90) and $\overline\kappa_{\rm row}$ for its cap-optimized version, the $L_{\rm row}^{\rm loc}$ of the [Sidelnikov localization](sidelnikov-localized-rates.md) page, and $H_{\rm sph}$ for $h_S$ and $B_{\rm KL}$ for the classical localized rate $L_{\rm clsl}^{\rm loc}$. Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. The source's $\kappa_r$ takes the infimum under $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5). Likewise its one-row rate $\kappa_{\rm row}$ in (90) takes the infimum under $2\Gamma_{\rm row}\ge s$, which equals the folder's $L_{\rm row}$ (strict constraint): by (11) the numerator $a(1+a)-b(1+b)$ of $\Gamma_{\rm row}$ is strictly decreasing in $b$ and $h_S(a)-h_S(b)$ is continuous, so a weakly feasible $(a,b)$ with $b>0$ is the limit of strictly feasible $(a,b')$ as $b'\uparrow b$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the third relation of the chain at the end of Corollary 1.3, $\overline\kappa_1(s)<\overline\kappa_{\rm row}(s)$ (p. 31), proved there in Lemma 7.4 (p. 62) and recalled in Corollary 7.6 (p. 64; version of 6 August 2026); the form stated here is a claimed statement of OpenAI's formal development accompanying that work (not read; unverified). The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [The localized one-row rate is strictly below the classical localized rate, as a statement](localized-row-rate-below-classical.md), with the bound $L_0^{\rm loc}(s)<\tfrac12\log_2\frac1{1-s}$ from its proof.

## Proof

This argument is derived here, without the source's own proof, which we have not read. Fix $0<s<1$, put $g(t)=\tfrac12\log_2\frac{1-t}{1-s}$ for $0\le t\le s$ and $q(u)=u(1+u)$, and for $a>0$ and $0\le b\le a$ let

$$S(a,b)=\frac{2(a-b)(1+a+b)}{(1+2a)\sqrt{a(1+a)}}=\frac{2(q(a)-q(b))}{(1+2a)\sqrt{q(a)}},$$

so that $L_{\rm row}(t)$ is the infimum of $h_S(a)-h_S(b)$ over $0<b<a$ with $t<S(a,b)$. This is the level-one problem with last coordinate $a_1=0$: there $2\Gamma=S(a_0,b_0)$ and $\Phi=h_S(a_0)-h_S(b_0)$.

**The localized one-row rate is the value at a limit point with $0<b<a$ and $0<t\le S(a,b)$.** Take $0<b_n<a_n$ and $0\le t_n\le s$ with $t_n<S(a_n,b_n)$ and $h_S(a_n)-h_S(b_n)+g(t_n)\to L_{\rm row}^{\rm loc}(s)$. Pass to a subsequence along which $t_n\to t$, and along which $a_n$, $b_n$ and $b_n/a_n$ converge, the first two possibly to $\infty$. Recall that $L_{\rm row}^{\rm loc}(s)<L_0^{\rm loc}(s)<g(0)$.

- If $a_n\to\infty$ and $b_n/a_n\to\rho$, then $S(a_n,b_n)\to1-\rho^2$, so $t\le1-\rho^2$. Also $h_S(u)=\log_2u+\log_2e+o(1)$ as $u\to\infty$, so $h_S(a_n)-h_S(b_n)\to\log_2(1/\rho)$, which is infinite for $\rho=0$ and always at least $\tfrac12\log_2\frac1{1-t}$. The limit would be at least $\tfrac12\log_2\frac1{1-t}+g(t)=g(0)$, which is too large.
- If $t=0$, the limit is at least $g(0)$, because $h_S(a_n)>h_S(b_n)$. This also rules out $a_n\to0$ and $a_n-b_n\to0$, since $S(a_n,b_n)\to0$ in both cases.
- So $a_n\to a$ and $b_n\to b$ with $0\le b<a<\infty$, and by continuity $0<t\le S(a,b)$ and $L_{\rm row}^{\rm loc}(s)=h_S(a)-h_S(b)+g(t)$. If $b$ were $0$, then $t\le S(a,0)$, the level-zero constraint for $a$ up to equality, and the value $h_S(a)+g(t)$ would be at least $L_0^{\rm loc}(s)$. So $b>0$.

**A positive last coordinate and a larger $b$ improve on this point.** A positive last coordinate alone does not help: it adds $h_S(a_1)>0$ to the objective. Fix instead

$$0<c<\frac{(1+2a)\,q(b)}{(1+2b)\sqrt{q(a)}}$$

and, for small $z>0$, take the level-one array $a_0=a$, $b_0=b+c\sqrt z$, $a_1=z$. As $z\to0$,

$$2\Gamma=S(a,b)+2\sqrt z\left(\frac{q(b)}{q(a)}-\frac{c(1+2b)}{(1+2a)\sqrt{q(a)}}\right)+O(z),$$

$$\Phi=h_S(a)-h_S(b)-c\sqrt z\,\log_2\frac{1+b}{b}+O\bigl(z\log\tfrac1z\bigr).$$

By the choice of $c$ the bracket is positive. So for small $z$ one has $2\Gamma>S(a,b)\ge t$ and $\Phi<h_S(a)-h_S(b)$. Hence $L_1(t)<h_S(a)-h_S(b)$, and $L_1^{\rm loc}(s)\le L_1(t)+g(t)<L_{\rm row}^{\rm loc}(s)$.

## Expansion

A formal proof can follow the two steps above: the limit of a minimizing sequence, with its three excluded boundary cases, and the expansions of $\Gamma$ and $\Phi$ in $\sqrt z$.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2 (version of 6 August 2026; a preprint): §1.2, Corollary 1.3, p. 31; §7.2, Lemma 7.4 and its proof, pp. 62–63; Proposition 7.3, p. 61 (not read; unverified).
- OpenAI, formal development accompanying *Ten Advances in Mathematics and Theoretical Computer Science*: claimed statement of the form above (not read; unverified).
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
