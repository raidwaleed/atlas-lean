# Honeycomb nearest-neighbour dispersion relation

Let $v_1,v_2$ be period generators of the [Honeycomb Bravais lattice](honeycomb-bravais.md) with nearest-neighbour distance $a>0$, and let $A,B$ label the two [Honeycomb Sites](honeycomb-sites.md) in each cell. For a real hopping coefficient $t \ne 0$, consider the discrete equations with prefactor $+t$ and $A$-to-$B$ cell offsets $0,-v_1,-v_2$, for all $(n,m)\in\mathbb{Z}^2$ and all times $T\in\mathbb{R}$:

$$
\begin{aligned}
i\,\partial_T\psi_A^{n,m}&=t\left(\psi_B^{n,m}+\psi_B^{n-1,m}+\psi_B^{n,m-1}\right),\\
i\,\partial_T\psi_B^{n,m}&=t\left(\psi_A^{n,m}+\psi_A^{n+1,m}+\psi_A^{n,m+1}\right).
\end{aligned}
$$

Let $\Lambda^\ast=\mathbb{Z}k_1\oplus\mathbb{Z}k_2$ be the dual lattice, with $k_\ell\cdot v_{\ell'}=2\pi\delta_{\ell\ell'}$, and let the Brillouin zone $\mathcal B$ be the set of points of $\mathbb{R}^2$ closer to the origin than to any other point of $\Lambda^\ast$. For momentum $k \in \mathcal B$, energy $\mathcal E \in \mathbb{R}$, and constant amplitudes $\alpha_A,\alpha_B \in \mathbb{C}$ with $(\alpha_A,\alpha_B) \ne (0,0)$, set

$$
\begin{pmatrix}\psi_A^{n,m}(T)\\\psi_B^{n,m}(T)\end{pmatrix}
=
\begin{pmatrix}\alpha_A\\\alpha_B\end{pmatrix}
e^{-i\mathcal E T}e^{ik\cdot(nv_1+mv_2)},
\qquad (n,m) \in \mathbb{Z}^2,\ T \in \mathbb{R}.
$$

Put $q(k)=1+e^{ik\cdot v_1}+e^{ik\cdot v_2}$. These Bloch data satisfy the discrete equations if and only if their amplitude vector is an eigenvector with eigenvalue $\mathcal E$ of the physical cell Bloch matrix

$$
C_t(k)=t\begin{pmatrix}0&\overline{q(k)}\\q(k)&0\end{pmatrix}.
$$

For each $k \in \mathcal B$, a nonzero amplitude vector for which these data satisfy the discrete equations exists if and only if

$$
\mathcal E \in \lbrace\mathcal E_-(k),\mathcal E_+(k)\rbrace,
\qquad
\mathcal E_\pm(k)=\pm|t|\left|1+e^{ik\cdot v_1}+e^{ik\cdot v_2}\right|.
$$

## Remarks

In the notation $a_1,a_2,\delta_3$ of the [Honeycomb nearest-neighbour tight-binding model](honeycomb-nearest-neighbour-tight-binding-model.md), put the sites $R$ and $R+\delta_3$ in the cell of $R\in\Lambda$. For $v_1=-a_1$ and $v_2=-a_2$ the three bonds at an $A$ site then have the cell offsets $0,-v_1,-v_2$, and for $\psi\in\ell^2$ the discrete equations are $i\,\partial_T\psi=H\psi$ for the operator $H$ of that model with hopping energy $-t$. This is not part of the formal statement.

## Sources

- C. L. Fefferman, J. P. Lee-Thorp and M. I. Weinstein, "Honeycomb Schrödinger operators in the strong binding regime", *Communications on Pure and Applied Mathematics* 71, 1178–1270 (2018), [doi.org](https://doi.org/10.1002/cpa.21735); locator in the accepted open version arXiv:1610.04930v2, Section 1.2, Eqs. (1.1)–(1.4) (nearest-neighbour equations, Bloch matrices, and dispersion relation).
