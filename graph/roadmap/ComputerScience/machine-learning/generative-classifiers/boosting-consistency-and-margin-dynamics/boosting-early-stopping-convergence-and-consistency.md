# Zhang-Yu convergence and consistency of boosting with early stopping

Greedy boosting with restricted, summably accurate steps drives the empirical convex loss to its infimum over the span of the base class, and boosting stopped where the uniform deviation over the reachable $\ell^1$-ball vanishes drives the population loss to its infimum when the span is rich enough. For a classification-calibrated loss this gives Bayes consistency.

**Theorem (Zhang–Yu).** Let $\mathcal H$ be a symmetric class of measurable base functions with $\sup_{h\in\mathcal H}\|h\|_\infty\le1$ that is pointwise separable (every $h\in\mathcal H$ is the pointwise limit of a sequence from one fixed countable subclass), let the labels $y$ lie in a finite set, let $\phi(\cdot,y)\ge0$ be convex and differentiable with a locally Lipschitz derivative for each label $y$, and let $A(F)=\mathbb E\,\phi(F(X),Y)$ with empirical version $\hat A(F)$ on $n$ i.i.d. samples. Consider greedy boosting $F_0=0$, $F_{k+1}=F_k+\alpha_kh_k$ with $|\alpha_k|\le\epsilon_k$, $\sum_k\epsilon_k=\infty$, $\sum_k\epsilon_k^2<\infty$, and step accuracy $\delta_k\ge0$ with $\sum_k\delta_k<\infty$:

$$
\hat A(F_k+\alpha_kh_k)\le\inf_{|\alpha|\le\epsilon_k,\ h\in\mathcal H}\hat A(F_k+\alpha h)+\delta_k.
$$

Assume that the choices are measurable: $\alpha_k$ and the value $h_k(x)$ are measurable functions of the sample, and of the sample and $x$, respectively. Let $s_k=\sum_{j<k}\epsilon_j$, so $F_k$ lies in $s_k\operatorname{conv}(\mathcal H)$; let $L_\phi(s)$ and $M_\phi(s)$ be the Lipschitz constant and the supremum of $\phi(\cdot,y)$ on $[-s,s]$ (uniformly in $y$), let $S_\phi(s)$ be the largest Lipschitz constant of the derivative of $\phi(\cdot,y)$ on $[-s,s]$ over all labels $y$, and let $R_n(\mathcal H)$ be the expected Rademacher complexity of $\mathcal H$. Assume $\sum_k\epsilon_k^2S_\phi(s_{k+1})<\infty$, which holds for example when the derivatives are Lipschitz on all of $\mathbb R$, as for the squared hinge loss.

1. (numerical convergence) For every $\bar F$ in the span of $\mathcal H$, $\hat A(F_k)\le\hat A(\bar F)+e_k(\bar F)$, where $e_k(\bar F)\to0$ as $k\to\infty$ and $e_k(\bar F)$ depends only on the $\ell^1$-norm of $\bar F$, on $(\epsilon_j)$, $(\delta_j)$ and on $\phi$, through $\max_y\phi(0,y)$ and $S_\phi$ (not on the sample). In particular $\limsup_k(\hat A(F_k)-\hat A(\bar F))\le0$; the comparison is one-sided.
2. (consistency) Suppose $\inf_{F\in\operatorname{span}\mathcal H}A(F)=\inf_FA(F)$, and let the stopping times $k_n$ be measurable functions of the sample (fixed numbers are a special case) with $k_n\to\infty$ in probability and

$$
L_\phi(s_{k_n})\,s_{k_n}\,R_n(\mathcal H)\to0\qquad\text{and}\qquad\frac{M_\phi(s_{k_n})}{\sqrt n}\to0\qquad\text{in probability}.
$$

Then $A(F_{k_n})\to\inf_FA(F)$ in probability. If moreover the labels are $\pm1$ and $\phi$ is classification calibrated, then $L(\operatorname{sign}F_{k_n})\to L^*$ in probability; without calibration nothing is claimed about classification.

**Weaker hypotheses.** The label set is finite only to make the bounds uniform. Item 1 and the convergence $A(F_{k_n})\to\inf_FA(F)$ in item 2 also hold for labels in any measurable space and a jointly measurable loss $\phi$, if $\sup_y\phi(0,y)$ is finite and, for every $s$, the constants $L_\phi(s)$, $M_\phi(s)$ and $S_\phi(s)$ with suprema over all labels are finite. An example is the squared error $\phi(u,y)=(u-y)^2$ with responses $y\in[-1,1]$.

The condition $\sum_k\epsilon_k^2S_\phi(s_{k+1})<\infty$ can be replaced by numbers $\rho_k\ge0$ with $\sum_k\rho_k<\infty$ that don't depend on the sample and bound the second-order remainder of every candidate step,

$$
\hat A(F_k+\alpha h)\le\hat A(F_k)+\alpha\,\partial_h\hat A(F_k)+\rho_k\qquad\text{for }|\alpha|\le\epsilon_k,\ h\in\mathcal H,
$$

where $\partial_h\hat A(F)$ is the derivative of $t\mapsto\hat A(F+th)$ at $t=0$. Then $e_k(\bar F)$ depends on the $\rho_j$ in place of $S_\phi$. For the exponential loss $\phi(u,y)=e^{-yu}$ with labels $\pm1$ such numbers exist for all $\epsilon_k$ and $\delta_k$ as in the theorem: the step zero is allowed, so $\hat A(F_k)\le1+\sum_j\delta_j$ for every $k$; a candidate step changes each margin by at most $\epsilon_k$; and Taylor's formula gives $\rho_k=\frac12\epsilon_k^2e^{\epsilon_k}\bigl(1+\sum_j\delta_j\bigr)$. The condition with $S_\phi(s)=e^s$ is stronger here, since for $\epsilon_k=1/(k+1)$ the series $\sum_k\epsilon_k^2S_\phi(s_{k+1})$ diverges. How far does item 1 extend if the derivative of $\phi$ is only locally Lipschitz and the remainders have no summable bound?

Part of this question has an answer on a page of its own: [Greedy boosting converges to the infimum of the empirical loss on every fixed sample](greedy-boosting-converges-on-a-fixed-sample.md). An error bound that does not depend on the sample is not part of that answer.

## Expansion

Analyze one boosting step as approximate coordinate descent, bounding the decrease of $\hat A$ through the second-order remainder $\epsilon_k^2S_\phi(s_{k+1})$, the step restriction and the slack $\delta_k$; summing against a comparator $\bar F$ gives the sample-free bound $e_k(\bar F)$. In detail, let $\bar F$ have $\ell^1$-norm $B$, let $D_k$ be the positive part of $\hat A(F_k)-\hat A(\bar F)$, and let $\rho_k=\frac12\epsilon_k^2S_\phi(s_{k+1})$, or as above under the weaker hypotheses. Up to an arbitrarily small excess, $\bar F-F_k$ is a combination of base functions with total weight at most $B+s_k$, so if $D_k>0$, convexity and the symmetry of $\mathcal H$ give some $h\in\mathcal H$ with $\partial_h\hat A(F_k)\le-D_k/(B+s_k)$, again up to an arbitrarily small excess. Hence $D_{k+1}\le(1-\epsilon_k/(B+s_k))D_k+\rho_k+\delta_k$ as soon as $\epsilon_k\le B+s_k$; for the finitely many other $k$ compare with the step zero, which gives $D_{k+1}\le D_k+\delta_k$. Since $\sum_k\epsilon_k/(B+s_k)=\infty$ and the $\rho_k$ and $\delta_k$ are summable, $D_k\to0$, with a bound that starts from $D_0\le\sup_y\phi(0,y)$ and doesn't involve the sample.

For part 2 let first $k_n$ be fixed numbers. The two displayed conditions make $\sup_{F\in s_{k_n}\operatorname{conv}\mathcal H}|\hat A(F)-A(F)|\to0$ in probability, by symmetrization and the contraction inequality (the term $2L_\phi(s)sR_n(\mathcal H)$) plus bounded differences (the term $M_\phi(s)\sqrt{2\log(1/\delta)/n}$). Then for any fixed $\bar F$ in the span, $A(F_{k_n})\le\hat A(F_{k_n})+o_p(1)\le\hat A(\bar F)+e_{k_n}(\bar F)+o_p(1)\le A(\bar F)+o_p(1)$; take $\bar F$ with $A(\bar F)$ close to the infimum.

If $k_n$ depends on the sample, use the deviation bound at a fixed index. Choose numbers $\tau_n\to0$ that bound both displayed quantities at $k_n$ with probability tending to one, and numbers $K_n$ with $\mathbb P(k_n\le K_n)\to1$. Let $m_n$ be the largest $k\le K_n$ at which both quantities are at most $\tau_n$; if there is no such $k$, which can happen only for finitely many $n$, put $m_n=0$. With probability tending to one $k_n\le m_n$, so $F_{k_n}$ lies in $s_{m_n}\operatorname{conv}\mathcal H$, where the deviation tends to zero in probability. Since $e_k(\bar F)$ does not depend on the sample, $e_{k_n}(\bar F)\to0$ in probability, and the comparison above goes through.

## Depends on

- [AdaBoost is greedy coordinate descent on the exponential loss](../../online-learning-and-boosting/adaboost/exp-loss-score-succ-le.md)

## Proof depends on

- [AdaBoost is greedy coordinate descent on the exponential loss](../../online-learning-and-boosting/adaboost/exp-loss-score-succ-le.md)

## Sources

- T. Zhang and B. Yu, *Boosting with early stopping: convergence and consistency*, Annals of Statistics 33(4) (2005), Sections 3–4. <https://doi.org/10.1214/009053605000000255>
