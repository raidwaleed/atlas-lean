# Rigollet-Vert rates for plug-in density level set estimators

Plug-in level set estimators built from kernel density estimates converge at explicit rates in excess mass and, with a positive offset, in symmetric difference, under local Hölder smoothness and a $\gamma$-exponent margin condition.

**Theorem (Rigollet–Vert).** Let $X_1,\dots,X_n$ be i.i.d. with density $p$ on $\mathbb R^d$ with respect to Lebesgue measure $Q$, fix $\lambda>0$, and let $\Gamma=\Gamma_p(\lambda)=\{p>\lambda\}$. Write $d_\Delta(G,\Gamma)=Q(G\triangle\Gamma)$ and $d_H(G,\Gamma)=\int_{G\triangle\Gamma}|p-\lambda|\,dQ$. Say $p$ has $\gamma$-exponent at level $\lambda$ with constants $c_0,\varepsilon_0$ if $Q(\{0<|p-\lambda|\le\varepsilon\})\le c_0\varepsilon^\gamma$ for $0<\varepsilon\le\varepsilon_0$ (flat parts $\{p=\lambda\}$ are allowed). Say $p$ is $(\beta,L,r)$-Hölder at $x_0$ if, with $m$ the largest integer less than $\beta$, $p$ is $m$ times continuously differentiable at $x_0$ and $|p(x)-p_{x_0}(x)|\le L\|x-x_0\|^\beta$ for every $x\in\mathbb R^d$ with $\|x-x_0\|<r$, where $p_{x_0}$ is the Taylor polynomial of $p$ at $x_0$ of degree $m$. A density on a smaller set is extended by zero, so conditions (i) and (ii) leave no jump at the boundary of that set.

For fixed positive $\beta,L,r,\gamma,\beta',L^*,\eta,c_0,\varepsilon_0$ let $\mathcal P_\Sigma$ be the class of densities $p$ such that (i) $p$ is $(\beta,L,r)$-Hölder at almost every point of $D(\eta)=\{\lambda-\eta<p<\lambda+\eta\}$, (ii) $p$ is $(\beta',L,r)$-Hölder at almost every point outside $D(\eta)$, (iii) $p$ has $\gamma$-exponent at level $\lambda$ with constants $c_0,\varepsilon_0$, and (iv) $p\le L^*$. Let $\hat p_n$ be the kernel density estimator with bandwidth $h_n$ and a bounded kernel that is supported in $[-1,1]^d$, has integral $1$ and has zero moments of every order from $1$ to the largest integer less than $\max(\beta,\beta')$, and let $\tilde\Gamma=\{\hat p_n\ge\lambda+\ell_n\}$.

If $\gamma\min(\beta,1)\le1$, then for any $c_h>0$ and any large enough $c_\ell$ there is a constant $C$, which does not depend on $p\in\mathcal P_\Sigma$ or on $n$, such that for $n\ge2$

$$
\sup_{\mathcal P_\Sigma}\mathbb E\,d_H(\Gamma,\tilde\Gamma)\le C\,n^{-\frac{(1+\gamma)\beta}{2\beta+d}}\quad\text{for }0\le\ell_n\le c_\ell n^{-\frac{\beta}{2\beta+d}},\ h_n=c_hn^{-\frac1{2\beta+d}},
$$

$$
\sup_{\mathcal P_\Sigma}\mathbb E\,d_\Delta(\Gamma,\tilde\Gamma)\le C\Big(\frac{n}{\log n}\Big)^{-\frac{\gamma\beta}{2\beta+d}}\quad\text{for }\ell_n=c_\ell h_n^{\beta},\ h_n=c_h\Big(\frac{n}{\log n}\Big)^{-\frac1{2\beta+d}}.
$$

The positive offset is what removes a flat part $\{p=\lambda\}$ from the estimate with high probability.

**Lower bounds on the cube (Theorem 5.1).** Let $\gamma\beta\le1$, and now take densities on $\mathcal X=[0,1]^d$ instead of $\mathbb R^d$. Conditions (i)–(iv) are then imposed on $\mathcal X$ only, so that no smoothness is required across its boundary, and $\eta>0$ may depend on the density. There exist class constants $L,r,\beta',L^*$ (with $L^*>\lambda$) and margin constants $c_0,\varepsilon_0$, depending on $\beta,\gamma,\lambda,d$, such that the class $\mathcal P_\Sigma^{\mathrm{lb}}$ defined in this way with these constants contains the source's hard family of densities taking values on both sides of $\lambda$. There is also a constant $c>0$ such that, for every $n\ge2$ and every estimator $\hat G_n$,

$$
\sup_{\mathcal P_\Sigma^{\mathrm{lb}}}\mathbb E\,d_H(\Gamma,\hat G_n)\ge c\,n^{-\frac{(1+\gamma)\beta}{2\beta+d}},\qquad\sup_{\mathcal P_\Sigma^{\mathrm{lb}}}\mathbb E\,d_\Delta(\Gamma,\hat G_n)\ge c\Big(\frac{n}{\log n}\Big)^{-\frac{\gamma\beta}{2\beta+d}}.
$$

Hence, over any class that contains $\mathcal P_\Sigma^{\mathrm{lb}}$ and on which the upper bounds above hold, the plug-in estimators are minimax optimal in both pseudo-distances when $\gamma\beta\le1$ (which implies the condition $\gamma\min(\beta,1)\le1$ above). The class $\mathcal P_\Sigma$ above does not automatically contain $\mathcal P_\Sigma^{\mathrm{lb}}$. The lower bound is not claimed for arbitrary constants: for instance, if $L^*<\lambda$ every density in the class has empty strict level set and the empty estimator has zero risk.

## Expansion

Show that the kernel estimator with such a kernel satisfies pointwise exponential deviation bounds, $\mathbb P(|\hat p_n(x)-p(x)|\ge\delta)\le2e^{-c_6nh^d\delta^2}$ for $\delta$ between twice the bias and a fixed constant, sharp inside $D(\eta)$ and weak outside. For $d_H$, integrate the probability that $x$ is misclassified against the $\gamma$-exponent over dyadic layers of $|p-\lambda|$, as in plug-in classification. For $d_\Delta$, use Proposition 2.1, $d_\Delta\le Q((\Gamma\triangle\tilde\Gamma)\cap\{p=\lambda\})+C\,d_H^{\gamma/(1+\gamma)}$, where the offset of order $h_n^\beta$ makes the first term negligible at the cost of the logarithmic factor.

Local pointwise convergence supplies two deviation scales: a local one near the level and a global one for errors farther away. The dyadic bound controls the near-level false-negative contribution to excess mass. The loss comparison separates symmetric difference into an off-plateau term controlled by excess mass and a plateau term controlled by the positive offset. It remains to establish both deviation scales for the kernel estimator, complete the false-positive and far-from-level estimates, and work through the paired-bump packings and information bounds for the two minimax lower bounds.

## Depends on

- [Kernel density estimator](../../../../Probability/nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)

## Proof depends on

- [Kernel density estimator](../../../../Probability/nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)
- [Local pointwise convergence of a density estimator](local-pointwise-convergence-of-a-density-estimator.md)
- [Symmetric-difference loss off the density plateau](symmetric-difference-loss-off-the-density-plateau.md)
- [Dyadic excess-mass bound near the density level](dyadic-excess-mass-bound-near-the-density-level.md)
- [A positive offset controls false-positive volume on the density plateau](positive-offset-controls-density-plateau-volume.md)

## Sources

- P. Rigollet and R. Vert, *Optimal rates for plug-in estimators of density level sets*, Bernoulli 15(4) (2009), Definitions 2.1, 4.1 and A.1, Proposition 2.1, Theorem 3.1, Corollary 4.1 and Theorem 5.1. <https://doi.org/10.3150/09-BEJ184> The source takes densities on a subset of $\mathbb R^d$ and asks only that some $\eta$, $c_0$ and $\varepsilon_0$ exist for each density; here, for the upper bounds, the density is on $\mathbb R^d$ and the three are fixed. Corollary 4.1 prints the offset for $d_\Delta$ as $c_\ell n^{-\beta/(2\beta+d)}\sqrt{\log n}$, which is of larger order than $h_n^\beta$ for its bandwidth. Theorem 3.1, applied with $\varphi_n=(nh_n^d)^{-1/2}$ as in the proof of the corollary, has the offset $c_\ell\varphi_n\sqrt{\log n}$, which is of the order $h_n^\beta$ used above.
