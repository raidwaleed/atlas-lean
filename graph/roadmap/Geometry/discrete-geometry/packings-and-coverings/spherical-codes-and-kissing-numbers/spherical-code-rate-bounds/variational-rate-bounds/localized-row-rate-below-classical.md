# The localized one-row rate is strictly below the classical localized rate, as a statement

This is the statement that, for every $0<s<1$,

$$L_{\rm row}^{\rm loc}(s)<L_0^{\rm loc}(s).$$

The source writes $\kappa_r$ for the level rate $L_r$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page and $\overline\kappa_r$ for its localization $L_r^{\rm loc}$; it writes $\kappa_{\rm row}$ for the one-row rate of its (90) and $\overline\kappa_{\rm row}$ for its cap-optimized version, the $L_{\rm row}^{\rm loc}$ of the [Sidelnikov localization](sidelnikov-localized-rates.md) page, and $H_{\rm sph}$ for $h_S$ and $B_{\rm KL}$ for the classical localized rate $L_{\rm clsl}^{\rm loc}$. Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. The source's $\kappa_r$ takes the infimum under $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5). Likewise its one-row rate $\kappa_{\rm row}$ in (90) takes the infimum under $2\Gamma_{\rm row}\ge s$, which equals the folder's $L_{\rm row}$ (strict constraint): by (11) the numerator $a(1+a)-b(1+b)$ of $\Gamma_{\rm row}$ is strictly decreasing in $b$ and $h_S(a)-h_S(b)$ is continuous, so a weakly feasible $(a,b)$ with $b>0$ is the limit of strictly feasible $(a,b')$ as $b'\uparrow b$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the fourth relation of the chain at the end of Corollary 1.3, $\overline\kappa_{\rm row}(s)<\overline\kappa_0(s)$ (p. 31), proved there in Lemma 7.4 (p. 62; version of 6 August 2026); the form stated here is a claimed statement of OpenAI's formal development accompanying that work (not read; unverified). The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [Level zero is the classical localized rate, as a statement](level-zero-is-the-classical-localized-rate.md), for $L_0(t)=h_S(a_0(t))$ with $a_0(t)=(1/\sqrt{1-t^2}-1)/2$.

## Proof

This argument is derived here, without the source's own proof, which we have not read. Fix $0<s<1$ and put $g(t)=\tfrac12\log_2\frac{1-t}{1-s}$ for $0\le t\le s$. For $a>0$ and $0\le b\le a$ let

$$S(a,b)=\frac{2(a-b)(1+a+b)}{(1+2a)\sqrt{a(1+a)}},$$

so that $L_{\rm row}(t)$ is the infimum of $h_S(a)-h_S(b)$ over $0<b<a$ with $t<S(a,b)$. The boundary value $b=0$ is level zero: there $S(a,0)=2\sqrt{a(1+a)}/(1+2a)$, which is $2\Gamma(a)$, and the objective is $h_S(a)$, since $h_S(0)=0$.

**The minimum at level zero lies at a positive $t$.** The function $h_S(a_0(t))+g(t)$ is continuous on $[0,s]$, and its minimum is $L_0^{\rm loc}(s)$. As $t\to0$ one has $a_0(t)=t^2/4+O(t^4)$, so $h_S(a_0(t))=O(t^2\log(1/t))=o(t)$, while $g(t)=g(0)-t/(2\ln2)+O(t^2)$. A small positive $t$ therefore gives less than $t=0$, where the value is $g(0)$. So $L_0^{\rm loc}(s)<g(0)$, and the minimum is attained at some $t_0\in(0,s]$. Put $\alpha=a_0(t_0)$. Then $\alpha>0$, $S(\alpha,0)=t_0$ and $L_0^{\rm loc}(s)=h_S(\alpha)+g(t_0)$.

**Raising $a$ and $b$ together keeps the constraint.** At $(\alpha,0)$ the partial derivatives of $S$ are

$$\partial_aS=\frac{1}{(1+2\alpha)^2\sqrt{\alpha(1+\alpha)}},\qquad\partial_bS=-\frac{2}{(1+2\alpha)\sqrt{\alpha(1+\alpha)}}.$$

Fix $K>2(1+2\alpha)$. Then $K\,\partial_aS+\partial_bS>0$, so $S(\alpha+K\beta,\beta)>t_0$ for all small $\beta>0$.

**The objective falls.** The function $h_S$ is concave with $h_S'(u)=\log_2\frac{1+u}{u}$, and $h_S(\beta)\ge\beta\log_2\frac1\beta$. Hence

$$h_S(\alpha+K\beta)-h_S(\beta)\le h_S(\alpha)+\beta\Bigl(K\log_2\frac{1+\alpha}{\alpha}-\log_2\frac1\beta\Bigr),$$

and the right side is less than $h_S(\alpha)$ as soon as $\beta<(\alpha/(1+\alpha))^K$. For small $\beta$ the pair $(\alpha+K\beta,\beta)$ thus shows $L_{\rm row}(t_0)<h_S(\alpha)$, and $L_{\rm row}^{\rm loc}(s)\le L_{\rm row}(t_0)+g(t_0)<L_0^{\rm loc}(s)$.

## Expansion

A formal proof can follow the three steps above: the order of $L_0$ at $0$ and the attained minimum, the derivative of the constraint at $b=0$, and the comparison of $\beta\log_2(1/\beta)$ with a linear cost.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2 (version of 6 August 2026; a preprint): §1.2, the paragraph after (11) and Corollary 1.3, p. 31; §7.2, Lemma 7.4 and its proof, pp. 62–63 (not read; unverified).
- OpenAI, formal development accompanying *Ten Advances in Mathematics and Theoretical Computer Science*: claimed statement of the form above (not read; unverified).
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
