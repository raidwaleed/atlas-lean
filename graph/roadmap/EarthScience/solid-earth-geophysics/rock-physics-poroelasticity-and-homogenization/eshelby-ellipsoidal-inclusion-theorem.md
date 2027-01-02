# Eshelby's ellipsoidal inclusion theorem

For real $\lambda,\mu$ let $C_{ijkl}=\lambda\delta_{ij}\delta_{kl}+\mu(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})$ be the isotropic stiffness tensor with Lamé parameters $\lambda,\mu$. For a tensor $A=(A_{ijkl})$ and a $3\times3$ matrix $e$ let $(A:e)_{ij}=\sum_{k,l}A_{ijkl}e_{kl}$. For $a=(a_1,a_2,a_3)$ with $a_1,a_2,a_3>0$ let $\Omega=\{x\in\mathbb{R}^3:\sum_ix_i^2/a_i^2<1\}$, and let $\chi_\Omega$ be its indicator function.

**Weak solutions.** Let $C^{\mathrm{in}},C^{\mathrm{out}}$ be constant stiffness tensors, let $C(x)=C^{\mathrm{in}}$ for $x\in\Omega$ and $C(x)=C^{\mathrm{out}}$ for $x\notin\Omega$, and let $e(x)$ be a matrix-valued eigenstrain field on $\mathbb{R}^3$. A displacement $u:\mathbb{R}^3\to\mathbb{R}^3$ is a weak solution of

$$\sum_{j,k,l}\partial_j\big(C_{ijkl}(x)(\partial_lu_k-e_{kl}(x))\big)=0\quad\text{in}\quad\mathbb{R}^3$$

if $u$ is Lipschitz, so that $\nabla u$ exists almost everywhere, and

$$\int_{\mathbb{R}^3}\sum_{i,j,k,l}C_{ijkl}(x)\big(\partial_lu_k-e_{kl}(x)\big)\,\partial_j\varphi_i\,dx=0$$

for every vector field $\varphi$ with compactly supported $C^1$ components. The condition $\nabla u\to0$ at infinity means that for every $\epsilon>0$ there is $R$ such that $|\partial_lu_k(x)|<\epsilon$ for all $k,l$ whenever $|x|>R$ and the partial derivative exists. Let $\varepsilon(u)=\frac12(\nabla u+\nabla u^{\mathsf T})$ be the strain of $u$.

There is a tensor-valued function $S(\nu,a)$, the Eshelby tensor, with $S(\nu,ta)=S(\nu,a)$ for every $t>0$, such that the following hold for all $a_1,a_2,a_3>0$ and all real $\lambda,\mu$ with $\mu>0$ and $3\lambda+2\mu>0$. Here $\nu=\lambda/(2(\lambda+\mu))$ is Poisson's ratio, $C$ is the stiffness tensor with Lamé parameters $\lambda,\mu$, and $S=S(\nu,a)$.

1. (Uniformity) Let $\varepsilon^*$ be a constant symmetric matrix, and let $u$ be a weak solution with $C^{\mathrm{in}}=C^{\mathrm{out}}=C$, eigenstrain $\varepsilon^*\chi_\Omega$ and $\nabla u\to0$ at infinity. At every point of $\Omega$ where $u$ is differentiable, the constrained strain is $\varepsilon(u)=S:\varepsilon^*$ and the stress is $C:(\varepsilon(u)-\varepsilon^*)=C:(S:\varepsilon^*-\varepsilon^*)$.

2. (Sphere) For $a_1=a_2=a_3$,

    $$S_{ijkl}=\frac{5\nu-1}{15(1-\nu)}\delta_{ij}\delta_{kl}+\frac{4-5\nu}{15(1-\nu)}\big(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}\big),$$

    so $S:\varepsilon^*$ is $\varepsilon^*$ multiplied by $(1+\nu)/(3(1-\nu))$ if $\varepsilon^*$ is a multiple of the identity matrix, and by $2(4-5\nu)/(15(1-\nu))$ if $\varepsilon^*$ is symmetric and trace-free.

3. (Inhomogeneity) Let $C^*$ be the isotropic stiffness tensor with Lamé parameters $\lambda^*,\mu^*$, where $\mu^*>0$ and $3\lambda^*+2\mu^*>0$, and let the remote strain $\varepsilon^\infty$ be a constant symmetric matrix. For a $3\times3$ matrix $\varepsilon$ put

    $$L(\varepsilon)=\varepsilon+S:\big(C^{-1}:((C^*-C):\varepsilon)\big),\qquad C^{-1}:\sigma=\frac{\sigma}{2\mu}-\frac{\lambda\operatorname{tr}(\sigma)}{2\mu(3\lambda+2\mu)}\,I,$$

    where $I$ is the identity matrix. Suppose that $L$ is injective on symmetric matrices, that $x\mapsto u(x)+\varepsilon^\infty x$ is a weak solution with $C^{\mathrm{in}}=C^*$, $C^{\mathrm{out}}=C$ and zero eigenstrain, and that $\nabla u\to0$ at infinity. Then there is a constant matrix $\varepsilon$ with $L(\varepsilon)=\varepsilon^\infty$ such that the strain $\varepsilon^\infty+\varepsilon(u)$ equals $\varepsilon$ at every point of $\Omega$ where $u$ is differentiable.

See [Eshelby tensor in principal axes and elliptic integrals](eshelby-tensor-in-principal-axes.md) for the source's claim that the components of $S$ in the principal axes are expressible through elliptic integrals.

## Remarks

The source's claims beyond the statement above. In items 1 and 3 the displacement $u$ is affine on $\Omega$, since it is Lipschitz and its strain is the same constant matrix almost everywhere there. So $u$ is differentiable at every point of $\Omega$, and the strain and the stress are uniform in $\Omega$.

The source's claim for an inhomogeneity is wider: if $\Omega$ is filled with a different isotropic material of stiffness $C^*$ and the solid is loaded by a uniform remote strain $\varepsilon^\infty$, then the strain inside $\Omega$ is uniform and equals $[I+S\,C^{-1}(C^*-C)]^{-1}\varepsilon^\infty$, whenever the bracketed fourth-order tensor is invertible on symmetric matrices. Item 3 is this claim for $\mu^*>0$ and $3\lambda^*+2\mu^*>0$, where $L$ is the bracketed tensor. In this generality it is false: for $C^*=0$ the tensor is invertible, but one can add to $u$ any $C^1$ field with compact support in $\Omega$. See [Ellipsoidal inhomogeneity with general isotropic stiffness](ellipsoidal-inhomogeneity-with-general-isotropic-stiffness.md) for the other $C^*$.

These remarks are not part of the formal statement.

## Proof sketch

The proof uses [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md) for the equations of elastic equilibrium.

## Sources

- J. D. Eshelby, The determination of the elastic field of an ellipsoidal inclusion, and related problems, *Proceedings of the Royal Society of London A* 241 (1957), pp. 376–396, [DOI:10.1098/rspa.1957.0133](https://doi.org/10.1098/rspa.1957.0133), credited for items 1 and 2 as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §2.9, pp. 56–68, and credited for the ellipsoidal inhomogeneity equivalent-inclusion equation in item 3 as presented in T. Mura, *Micromechanics of Defects in Solids*, 2nd ed., Martinus Nijhoff / Springer Netherlands (1987), [DOI:10.1007/978-94-009-3489-4](https://doi.org/10.1007/978-94-009-3489-4), Chapter 4 (Ellipsoidal inhomogeneities), pp. 177–239 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §2.9, pp. 56–68, for items 1 and 2 (not read; unverified).
- T. Mura, *Micromechanics of Defects in Solids*, 2nd ed., Martinus Nijhoff / Springer Netherlands (1987), [DOI:10.1007/978-94-009-3489-4](https://doi.org/10.1007/978-94-009-3489-4), Chapter 4 (Ellipsoidal inhomogeneities), pp. 177–239, for item 3 (not read; unverified).
