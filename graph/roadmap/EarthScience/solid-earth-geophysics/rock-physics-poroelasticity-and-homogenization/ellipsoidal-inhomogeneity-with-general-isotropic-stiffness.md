# Ellipsoidal inhomogeneity with general isotropic stiffness

Let $\Omega=\{x\in\mathbb{R}^3:\sum_ix_i^2/a_i^2<1\}$ with $a_1,a_2,a_3>0$, let $\lambda,\mu$ be real numbers with $\mu>0$ and $3\lambda+2\mu>0$, and let $C$ be the isotropic stiffness tensor with the Lamé parameters $\lambda,\mu$. Let $S$ be the Eshelby tensor for $\lambda,\mu$ and $\Omega$ in [Eshelby's ellipsoidal inclusion theorem](eshelby-ellipsoidal-inclusion-theorem.md). Weak solutions, which are Lipschitz, and the condition $\nabla u\to0$ at infinity are those of that page. Let $\lambda^*,\mu^*$ be any real numbers, let $C^*$ be the isotropic stiffness tensor with the Lamé parameters $\lambda^*,\mu^*$, and for symmetric $3\times3$ matrices $\varepsilon$ put, as in item 3 of that theorem,

$$L(\varepsilon)=\varepsilon+S:\big(C^{-1}:((C^*-C):\varepsilon)\big).$$

For a symmetric matrix $\varepsilon^\infty$ call $u$ a *solution for $\varepsilon^\infty$* if $x\mapsto u(x)+\varepsilon^\infty x$ is a weak solution with $C^{\mathrm{in}}=C^*$, $C^{\mathrm{out}}=C$ and zero eigenstrain, and $\nabla u\to0$ at infinity.

**Theorem.**

1. If $L$ is injective, then for every $\varepsilon^\infty$ there is a solution for $\varepsilon^\infty$ whose strain $\varepsilon^\infty+\varepsilon(u)$ is, throughout $\Omega$, the matrix $\varepsilon$ with $L(\varepsilon)=\varepsilon^\infty$.
2. If $L$ is injective, then the following are equivalent: for every $\varepsilon^\infty$, every solution for $\varepsilon^\infty$ has this strain $\varepsilon$ almost everywhere in $\Omega$; the only solutions for $\varepsilon^\infty=0$ are the constant functions.
3. If $\mu^*=\mu$ and $\lambda^*+2\mu\ne0$, or if $m_0=\min(\mu,\mu^*)>0$ and $3\lambda^*+2\mu^*+4m_0>0$, then $L$ is injective and the only solutions for $\varepsilon^\infty=0$ are the constant functions.
4. If $C^*=0$, then $L$ is injective, and some solution for $\varepsilon^\infty=0$ is not constant.

This theorem is derived here. Item 3 includes inclusions with zero or negative bulk modulus $\lambda^*+\frac23\mu^*$, and its second condition contains the case $\mu^*>0$, $3\lambda^*+2\mu^*>0$ of Eshelby's theorem.

## Depends on

- [Eshelby's ellipsoidal inclusion theorem](eshelby-ellipsoidal-inclusion-theorem.md), for the ellipsoid, weak solutions, the Eshelby tensor and the map $L$

## Proof depends on

- [Eshelby's ellipsoidal inclusion theorem](eshelby-ellipsoidal-inclusion-theorem.md), item 1

## Proof sketch

*Item 1.* Since $L$ is an injective linear map on the symmetric matrices, there is $\varepsilon$ with $L(\varepsilon)=\varepsilon^\infty$. Put $e=-C^{-1}:((C^*-C):\varepsilon)$. With the fundamental solution $G$ of the equations of elasticity for $C$, $\operatorname{div}(C:\nabla G)=-\delta$, the field $v_i=-\sum_{j,k}(C:e)_{kj}\,\partial_j(G_{ik}*\chi_\Omega)$ is a weak solution for the stiffness $C$ and the eigenstrain $e\chi_\Omega$; its gradient is bounded and of order $|x|^{-3}$ at infinity. In $\Omega$ its strain is $S:e$ by item 1 of Eshelby's theorem, so $\varepsilon^\infty+S:e=\varepsilon$, and the stress $C:(\varepsilon-e)$ is $C^*:\varepsilon$. So $v$ is a solution for $\varepsilon^\infty$ with the strain $\varepsilon$ in $\Omega$.

*Decay and energy.* Let $w$ be a solution for $\varepsilon^\infty=0$. Outside $\Omega$ it solves the equations of elasticity, its gradient tends to $0$, and the total force on $\Omega$ is $0$; so $w$ is a constant plus $O(|x|^{-2})$ with a gradient of order $|x|^{-3}$. Testing the equation with $w$ gives

$$\int_{\mathbb R^3}(C(x):\varepsilon(w)):\varepsilon(w)\,dx=0,$$

where $C(x)$ is $C^*$ in $\Omega$ and $C$ outside.

*Item 2.* If every $w$ is constant, then every solution for $\varepsilon^\infty$ differs from the one of item 1 by a constant. Conversely, the first statement for $\varepsilon^\infty=0$ gives $\varepsilon(w)=0$ almost everywhere in $\Omega$. Then the integral shows $\varepsilon(w)=0$ outside $\Omega$ too, so $w$ is a rigid motion whose gradient tends to $0$, hence constant.

*Item 3, first condition.* Here $\mu\Delta w+\nabla((\lambda(x)+\mu)\operatorname{div}w)=0$ in the sense of distributions, where $\lambda(x)$ is $\lambda^*$ in $\Omega$ and $\lambda$ outside. Taking the divergence, $(\lambda(x)+2\mu)\operatorname{div}w$ is harmonic; it is bounded and tends to $0$, so it is $0$, and $\operatorname{div}w=0$. Then $\nabla w$ is harmonic and tends to $0$, so $w$ is constant.

*Item 3, second condition.* Let $A=\int|\nabla w|^2$ and $B=\int(\operatorname{div}w)^2$. By integration by parts $A\ge B$, and twice the integral of the squared norm of the trace-free part of $\varepsilon(w)$ is $A+\frac13B$. Write $\mu(x)$ and $K(x)=\lambda(x)+\frac23\mu(x)$ for the shear and the bulk modulus at $x$. The vanishing integral is at least $m_0(A-B)+\int(K(x)+\frac43m_0)(\operatorname{div}w)^2\,dx\ge\min(m_0,c)A$, where $c>0$ is the smaller of the two values of $K(x)+\frac43m_0$. So $A=0$.

*Item 3, injectivity.* If $L(\varepsilon)=0$, the construction of item 1 for $\varepsilon^\infty=0$ gives a solution with the strain $\varepsilon$ in $\Omega$. It is constant, so $\varepsilon=0$.

*Item 4.* Here $L(\varepsilon)=\varepsilon-S:\varepsilon$. Suppose that $S:\varepsilon=\varepsilon$, and let $v$ be the field of item 1 for the eigenstrain $e=\varepsilon$. Its stress vanishes in $\Omega$, so testing the equation with $v$ shows that its strain vanishes outside $\Omega$. So $v$ is constant outside $\Omega$. Inside it is affine, and it is continuous, so it is constant and $\varepsilon=0$. Every $C^1$ field with compact support in $\Omega$ is a solution for $\varepsilon^\infty=0$, and not all of these fields are constant.

## Expansion

- For a formal proof: show from the equations outside the ellipsoid, the condition $\nabla w\to0$ at infinity and the zero total force that a solution $w$ for $\varepsilon^\infty=0$ is a constant plus $O(|x|^{-2})$ with a gradient of order $|x|^{-3}$, and justify testing the equation with $w$ by a cut-off at large radius.

## Sources

- The theorem and its proof are derived here. T. Mura, *Micromechanics of Defects in Solids*, 2nd ed., Martinus Nijhoff / Springer Netherlands (1987), [DOI:10.1007/978-94-009-3489-4](https://doi.org/10.1007/978-94-009-3489-4), Chapter 4 (Ellipsoidal inhomogeneities), pp. 177–239, is credited for the equivalent-inclusion equation that $L$ expresses (not read; unverified).
