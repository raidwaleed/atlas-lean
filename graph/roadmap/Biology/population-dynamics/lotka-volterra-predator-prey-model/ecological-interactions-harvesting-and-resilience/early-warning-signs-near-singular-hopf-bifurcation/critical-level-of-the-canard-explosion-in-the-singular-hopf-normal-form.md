# Critical level of the canard explosion in the singular Hopf normal form

Consider the planar fast subsystem of the singular Hopf normal form with the slow variable frozen at $\lambda$,

$$u'=\delta(\alpha+F_{13}\lambda)u+v+\tfrac12u^2+\tfrac{\delta}{6}F_{111}u^3,\qquad v'=-u,$$

with $F_{13}>0$, $F_{111}<0$ and $0<\delta\ll1$. Its equilibrium at the origin has eigenvalues $\sigma_{1,2}=\tfrac12\big(\delta(\alpha+F_{13}\lambda)\pm\sqrt{\delta^2(\alpha+F_{13}\lambda)^2-4}\big)+O(\delta^2)$, so a supercritical Hopf bifurcation occurs at $\lambda_H(\alpha)=-\alpha/F_{13}+O(\delta)$. The $u$-nullcline $v=-\big(\delta(\alpha+F_{13}\lambda)+u/2+\tfrac{\delta}{6}F_{111}u^2\big)u$ is S-shaped, with fold points at $u_f^\pm=\big(-1\pm\sqrt{1-2\delta^2F_{111}(\alpha+F_{13}\lambda)}\big)/(\delta F_{111})$.

**The source's picture.** For $\alpha$ above a threshold $\alpha_c$, the source describes the Hopf limit cycle $\Gamma^\lambda_\alpha$ as growing with $\lambda$ while the separatrix threshold $v^\star_\alpha(\lambda)$ between small (Type I) and large (Type II) oscillations decreases, so that there is a unique level $\lambda_c(\alpha)$ at which the separatrix closes: cycles are small for $\lambda<\lambda_c(\alpha)$ and large for $\lambda>\lambda_c(\alpha)$ (a canard explosion). This splits the $(\alpha,\lambda)$ plane into three regimes: no large oscillations ($\alpha\le\alpha_c$), small cycles ($\lambda_H<\lambda\le\lambda_c$) and large cycles ($\lambda_c<\lambda\le0$). This description of the regimes is the source's. It is not derived here, and it is not claimed to follow from the hypothesis (T) used below.

**Closing levels of the local threshold.** From here on $v^\star_\alpha(\lambda)$ is the local threshold of the [separatrix criterion](separatrix-criterion-for-large-amplitude-oscillations-near-a-singular-hopf-bifurcation.md), defined where the hypothesis (T) of that page holds. A *closing level* is a level $\lambda$ for which the orbit from $(0,v^\star_\alpha(\lambda))$ is periodic. The frozen system, and with it this threshold, depends on $\alpha$ and $\lambda$ only through $\mu=\alpha+F_{13}\lambda$. So a value $\mu_c$ of $\mu$ at which the orbit closes gives the closing level $(\mu_c-\alpha)/F_{13}$ for every $\alpha$, and this level is negative exactly for $\alpha>\mu_c$. Each such value plays the part of $\alpha_c$ in this local problem. It is not identified here with a bound defined by planar orbits that miss the singular canard.

**Proposition.** Fix $F_{13}>0$ and $F_{111}<0$, and let $\alpha$ stay bounded. As $\delta$ decreases to zero, every closing level $\lambda_c$ with $0<\alpha+F_{13}\lambda_c\le\alpha$ satisfies

$$\lambda_c=\tilde\lambda_\delta(\alpha)+O(\delta^2),\qquad \tilde\lambda_\delta(\alpha)=\frac{1}{F_{13}}\left(\frac{2-\sqrt{4+2\delta^2F_{111}^2}}{\delta^2F_{111}}-\alpha\right).$$

The constant in $O(\delta^2)$ depends only on $F_{13}$ and $F_{111}$, and how small $\delta$ has to be depends also on the bound for $\alpha$. This estimates the closing levels that exist. That there is one, and that it is the only one, are separate statements and not part of the proposition.

## Expansion

Parametrize the separatrix by time from $(0,v^\star_\alpha(\lambda))$ and differentiate the vector field repeatedly at $\tau=0^+$. With $\mu=\alpha+F_{13}\lambda$ and $v^\star=v^\star_\alpha(\lambda)$, the fourth derivative is

$$u_*^{(iv)}(0)=\delta v^\star\big[F_{111}(v^\star)^2+4\mu v^\star+\mu(\delta^2\mu^2-2)\big].$$

The source compares the separatrix with the level set $u^{(iv)}=0$ near $(0,v^\star)$ and requires the quadratic in $v^\star$ to have roots of size $1\pm O(\delta)$, to match the closed separatrix at the canard level. For $\mu>0$, real roots need $\mu\ge\big(2-\sqrt{4+2\delta^2F_{111}^2}\big)/(\delta^2F_{111})$, and solving for $\lambda$ gives $\tilde\lambda_\delta(\alpha)$. The quadratic suggests the leading value. Its discriminant gives only a necessary inequality for real roots, not a closing condition. A return estimate is needed for the stated error.

**The return estimate.** Put $B=-F_{111}$, $t=\delta B$, $R=1/t$ and $a=\mu/B$. On the part of the closed orbit with $u'>0$ let $s(u)$ be the speed $u'$; it satisfies $s'(u)=ta+u-\tfrac t2u^2-\tfrac us$. Let $0<a\le M$ and take $t\le\tfrac18$ and $tM\le\tfrac18$. A good expansion has a page for each of these steps:

1. The first arc from the local threshold reaches $u=R$, and its speed there is the smaller root of $s^2-R\big(\tfrac R2+ta\big)s+R^2=0$. Hence $s(R)=2+O(t^2)$.
2. The closed orbit turns to the left of $-\tfrac R2$, so $s$ is defined and positive on $[-\tfrac R4,R]$, and $\tfrac14\le s\le3$ there.
3. Let $P(u)=1+\tfrac{tu}2+\tfrac{t^2(u^2+2)}4$. On $[-\tfrac R4,R]$ one has $\tfrac78\le P\le2$, and $E=s-P$ satisfies

    $$E'-\frac{u}{sP}\,E=t\big(a-\tfrac12\big)-\frac{t^3}{8P}\big(u^4+4u^2+tu(u^2+2)\big).$$

4. The weight $W(u)=\exp\big(-\int_0^u\frac{z}{s(z)P(z)}\,dz\big)$ lies between $e^{-16u^2/7}$ and $e^{-u^2/12}$. Multiplying by $W$ and integrating over $[-\tfrac R4,R]$ gives $t\big(a-\tfrac12\big)\int W=O(t^3)$. So $a=\tfrac12+O(t^2)$, that is $\mu=-\tfrac12F_{111}+O(\delta^2)$, and $\alpha+F_{13}\tilde\lambda_\delta(\alpha)$ has the same expansion.

The source reads the formula as an explicit parameter value past which a slowly drifting predator level triggers large-amplitude population oscillations; this frozen calculation does not establish a trigger for a varying slow coordinate.

## Depends on

- [Separatrix criterion for large-amplitude oscillations near a singular Hopf bifurcation](separatrix-criterion-for-large-amplitude-oscillations-near-a-singular-hopf-bifurcation.md)

## Sources

- S. Sadhu, *Analysis of long-term transients and detection of early warning signs of major population changes in a two-timescale ecosystem*, arXiv:2105.09411 (2021), Sections 3.2–3.3 and Proposition 3.1. <https://doi.org/10.48550/arXiv.2105.09411> The estimate for the closing levels of the local threshold is derived here.
