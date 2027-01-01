# Only constant bounded stationary states for the nonlocal Fisher–KPP equation with small nonlocality

The stationary **nonlocal Fisher–KPP equation** on $\mathbb R^d$, with a kernel $\phi$ and a parameter $\mu$, is

$$0=\Delta u+\mu u(1-\phi*u),\qquad x\in\mathbb R^d.$$

Its rescaled form is $0=\Delta u+u(1-\phi_\sigma*u)$, where $\phi_\sigma(x)=\sigma^{-d}\phi(x/\sigma)$ for $\sigma>0$, and at $\sigma=0$ the term $\phi_\sigma*u$ is $u$ itself.

The evolution equation $u_t=\Delta u+\mu u(1-\phi*u)$ on $\mathbb R^d$ models a population whose per-capita growth is limited by competition with neighbors weighted by the kernel $\phi$. The rescaling is $\tilde x=\sigma x$ with $\mu=\sigma^2$, and $\phi_\sigma\to\delta$ as $\sigma\to0$. The constants $u\equiv0$ and $u\equiv1$ always solve both equations when $\int\phi=1$.

**Theorem.** Assume (A): $\phi\in L^1(\mathbb R^d)$, $\phi\ge0$, $\int_{\mathbb R^d}\phi=1$. For every $K>1$ there is $\sigma_0>0$ (and $\mu_0>0$) such that, for $\sigma\in[0,\sigma_0]$ (respectively $\mu\in(0,\mu_0]$), the only nonnegative bounded classical solutions $u\in C^2_b(\mathbb R^d)$ with $\|u\|_{C^2_b}\le K$ of the rescaled (respectively the original) stationary equation are $u\equiv0$ and $u\equiv1$. Here $\|u\|_{C^2_b}\le K$ means that $u$ is $C^2$ and $|u(x)|$, $\|Du(x)\|$ and $\|D^2u(x)\|$ (operator norms) are each at most $K$ for every $x$.

## Proof sketch

At $\sigma=0$ the equation is the local problem $\Delta u+u(1-u)=0$. Its only bounded nonnegative solutions on $\mathbb R^d$ are $0$ and $1$. For the equation $\Delta u+uf(u)=0$ with $f$ decreasing, $f'<0$ and $f$ negative for large arguments, a theorem of Kong and Shen, as cited in version 1 of the preprint (arXiv:1307.3480v1, Theorem 2.2), gives uniqueness among the positive solutions with $\inf u>0$. The proof treats small $\sigma$ as a perturbation of this local problem. One way to do this uses Sobolev spaces with the polynomial weight $(1+|x|^2)^{-l}$, $l>\tfrac d2$: for $p>\max(d,1)$, take the weighted $W^{2,p}$ and $L^p$ norms uniformly over all translates of the weight. There the linearization at $u\equiv1$ for $\sigma=0$, $\mathcal L_1=\Delta-1$, is invertible with bounded inverse, and convolution with $\phi_\sigma$ tends to the identity in operator norm from the first space to the second as $\sigma\to0$. So the implicit function theorem keeps $u\equiv1$ isolated (version 1, Proposition 4.2). Near $u\equiv0$ the linearization $\Delta+1$ has only purely oscillatory bounded kernel elements (Hörmander's description of exponential solutions, as cited in version 1, Proposition 5.2), and these are incompatible with nonnegativity, which excludes a branch of nonnegative solutions bifurcating from $0$ (version 1, Proposition 5.5).

## Remarks

The source's claims beyond the statement above. For $d=1$ and kernels with $\phi(0)>0$, $\nabla\phi\in C_b$ and a finite second moment, Berestycki–Nadin–Perthame–Ryzhik had shown the same conclusion without the a priori $C^2_b$ bound (as cited in version 1, Theorem 1.1). The theorem extends it to all dimensions under integrability alone, at the cost of the bound $K$, on which $\sigma_0$ depends. For large nonlocality, nonconstant stationary patterns can appear, so the smallness of $\sigma$ is essential.

## Sources

- Franz Achleitner, Christian Kuehn, "On Bounded Positive Stationary Solutions for a Nonlocal Fisher-KPP Equation", arXiv:1307.3480v4 (2014), assumption (A), equations (3), (5) and (6), Theorem 2.1 (Theorem 1.1 there is the d = 1 result of Berestycki et al.); published in Nonlinear Anal. 112 (2015) 15–29, <https://doi.org/10.1016/j.na.2014.09.004>.
- Franz Achleitner, Christian Kuehn, "On Bounded Positive Stationary Solutions for a Nonlocal Fisher-KPP Equation", arXiv:1307.3480v1 (12 July 2013), called version 1 above, equations (3), (5) and (6), Theorem 1.1 (after Berestycki et al.), Theorems 2.1 and 2.2, Propositions 4.2, 5.2 and 5.5, <https://doi.org/10.48550/arXiv.1307.3480>.
