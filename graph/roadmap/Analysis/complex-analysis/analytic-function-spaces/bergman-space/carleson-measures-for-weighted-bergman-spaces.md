# Carleson measures for weighted Bergman spaces of the unit disc

Let $\mathbb D$ be the [open unit disc](disc.md). For $a\in\mathbb D$ and $0 < r < 1$ let

$$
\Delta(a,r)=\{z\in\mathbb D:|z-a| < r\,|1-\bar az|\}
$$

be the pseudohyperbolic disc with centre $a$ and radius $r$. Let $0 < p < \infty$, $\alpha>-1$ and $0 < r < 1$ be real numbers, let $A_\alpha$ and $A^p_\alpha$ be the measure and the space of the page [Weighted Bergman spaces $A^p_\alpha$ of the unit disc](weighted-bergman-space.md), and let $\mu$ be a nonnegative Borel measure on $\mathbb D$. Then the following two conditions are equivalent:

1. there is a constant $C < \infty$ with $\int_{\mathbb D}|f|^p\,d\mu\le C\int_{\mathbb D}|f|^p\,dA_\alpha$ for every $f\in A^p_\alpha$;
2. there is a constant $C' < \infty$ with $\mu(\Delta(a,r))\le C'(1-|a|^2)^{\alpha+2}$ for every $a\in\mathbb D$.

Condition 1 does not contain $r$, and condition 2 does not contain $p$. So, for given $\alpha$ and $\mu$, if one of the conditions holds for one choice of $p$ and $r$, then both hold for every choice.

## Remarks

Let $\beta(z,a)=\operatorname{artanh}\bigl|\frac{z-a}{1-\bar az}\bigr|$ be the hyperbolic distance on $\mathbb D$ for the metric $|dz|/(1-|z|^2)$. Then $\Delta(a,r)$ is the set of all $z\in\mathbb D$ with $\beta(z,a) < \operatorname{artanh}r$, a hyperbolic disc. This is not part of the statement.

## Expansion

Constants $C_1,C_2$ below depend on $\alpha$, $p$ and $r$ at most. For $a\in\mathbb D$ let $\phi_a(z)=(z-a)/(1-\bar az)$, a holomorphic bijection of $\mathbb D$ with inverse $\phi_{-a}$. Then $\Delta(a,r)=\{z:|\phi_a(z)| < r\}$. For $z=\phi_{-a}(v)$ one has

$$
1-\bar az=\frac{1-|a|^2}{1+\bar av},\qquad1-|z|^2=\frac{(1-|a|^2)(1-|v|^2)}{|1+\bar av|^2},\qquad|\phi_a'(z)|=\frac{1-|a|^2}{|1-\bar az|^2}=\frac{|1+\bar av|^2}{1-|a|^2}.
$$

*From 1 to 2.* Let $f_a(z)=(1-|a|^2)^{(\alpha+2)/p}(1-\bar az)^{-2(\alpha+2)/p}$, with the principal branch of the power, which is holomorphic where $\operatorname{Re}(1-\bar az)>0$. By the formulas above, $|f_a(z)|^p(1-|z|^2)^\alpha=(1-|\phi_a(z)|^2)^\alpha|\phi_a'(z)|^2$. The change of variables $v=\phi_a(z)$ gives $\int_{\mathbb D}|f_a|^p\,dA_\alpha=\int_{\mathbb D}dA_\alpha=1$. For $z\in\Delta(a,r)$ we have $|1-\bar az|\le(1-|a|^2)/(1-r)$, so $|f_a(z)|^p\ge(1-r)^{2(\alpha+2)}(1-|a|^2)^{-(\alpha+2)}$. Condition 1 for $f_a$ gives condition 2 with $C'=C(1-r)^{-2(\alpha+2)}$.

*A local bound.* Let $g$ be holomorphic on $\mathbb D$ and $0 < \varrho < 1$. Then $|g(0)|^p$ is at most the mean of $|g(\varrho e^{i\theta})|^p$ over $\theta$. This is clear if $g(0)=0$; otherwise apply Jensen's inequality for the logarithm of an analytic function, and then Jensen's inequality for the convex function $x\mapsto e^{px}$. Here $\log|g(\varrho e^{i\theta})|$ is integrable over $\theta$, and $g$ has at most finitely many zeros on the circle. Integration over $0 < \varrho < r$ with the weight $2\varrho\,d\varrho$ gives $r^2|g(0)|^p\le\frac1\pi\int_{|v| < r}|g|^p\,dA$. For $f$ holomorphic on $\mathbb D$ and $z\in\mathbb D$, take $g=f\circ\phi_{-z}$ and change variables by $w=\phi_{-z}(v)$. By the formulas above, with $z$ and $w$ in the places of $a$ and $z$, we have $|\phi_z'(w)|\le4/(1-|z|^2)$ on $\Delta(z,r)$, and the quotient $(1-|w|^2)/(1-|z|^2)$ lies between $(1-r^2)/4$ and $(1-r)^{-2}$ there. Hence

$$
|f(z)|^p\le\frac{C_1}{(1-|z|^2)^{\alpha+2}}\int_{\Delta(z,r)}|f(w)|^p\,dA_\alpha(w)\le C_1C_2\int_{\Delta(z,r)}\frac{|f(w)|^p}{(1-|w|^2)^{\alpha+2}}\,dA_\alpha(w).
$$

*From 2 to 1.* The discs $\Delta(a,r)$, for $a$ in a countable dense subset of $\mathbb D$, cover $\mathbb D$, so $\mu$ is σ-finite by condition 2. Integrate the local bound against $\mu$. The set of all pairs $(z,w)$ with $w\in\Delta(z,r)$ is open, and $\mu$ and $A_\alpha$ are σ-finite. By Tonelli's theorem, and since $w\in\Delta(z,r)$ exactly when $z\in\Delta(w,r)$,

$$
\int_{\mathbb D}|f|^p\,d\mu\le C_1C_2\int_{\mathbb D}\frac{|f(w)|^p\,\mu(\Delta(w,r))}{(1-|w|^2)^{\alpha+2}}\,dA_\alpha(w)\le C_1C_2C'\int_{\mathbb D}|f|^p\,dA_\alpha.
$$

This is a proof, and it is not part of the statement.

- Source-check: look in Luecking's article and in the book of Hedenmalm, Korenblum and Zhu for the characterisation of these measures by hyperbolic or pseudohyperbolic discs, compare the statement with it and give the place.

## Depends on

- [The open unit disc](disc.md)
- [Weighted Bergman spaces $A^p_\alpha$ of the unit disc](weighted-bergman-space.md)

## Proof depends on

- [Values, derivatives and inverse of the disc map sending a point to zero](../../geometric-function-theory/schwarz-pick-lemma/values-derivatives-and-inverse-of-the-disc-map-sending-a-to-zero.md)
- [Jensen's inequality for the logarithm of an analytic function](../../entire-functions/value-distribution-and-zeros/log-norm-le-circle-average-log-norm.md)
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Nonnegative polar integration on the complex plane](../../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md)
- [Changing variables for a nonnegative integrand](../../../real-functions/multivariable-calculus/integration-in-several-variables/the-jacobian-change-of-variables-formula/changing-variables-for-a-nonnegative-integrand.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Integrating the logarithm around a circle](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/circle-integrability-of-a-meromorphic-logarithmi/integrating-the-logarithm-around-a-circle.md)
- [The real Jacobian determinant of a holomorphic map is the squared modulus of its complex determinant](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/real-jacobian-as-the-squared-modulus-of-the-complex-jacobian.md)

## Sources

- D. H. Luecking, "A technique for characterizing Carleson measures on Bergman spaces", *Proceedings of the American Mathematical Society* 87 (1983), 656–660 (not read; unverified).
- H. Hedenmalm, B. Korenblum and K. Zhu, *Theory of Bergman Spaces*, Graduate Texts in Mathematics 199, Springer, 2000 (not read; unverified).
