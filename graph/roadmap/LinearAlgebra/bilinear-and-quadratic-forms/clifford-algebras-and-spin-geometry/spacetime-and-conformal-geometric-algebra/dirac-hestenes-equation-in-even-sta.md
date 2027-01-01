# Dirac–Hestenes equation in the even Spacetime Algebra

Fixing the standard Dirac representation and reference spinor gives an exact equivalence between the complex four-component Dirac equation and the real Dirac–Hestenes equation $\nabla \psi I \sigma_3 - e A \psi = m \psi \gamma_0$ for fields $\psi$ with values in $C\ell^+(1, 3)$, replacing $i$ by right-multiplication with $I\sigma_3 = \gamma_2 \gamma_1$.

Let $U \subseteq \mathbb{R}^{1, 3}$ be open, let $m \in \mathbb{R}$ (mass) and $e \in \mathbb{R}$ (charge) in natural units $\hbar = c = 1$, and let $A = A^\mu \gamma_\mu : U \to \mathbb{R}^{1, 3}$ be a continuous electromagnetic $4$-potential. Let $\gamma_0, \gamma_1, \gamma_2, \gamma_3$ be the orthonormal frame of the [Spacetime Algebra](spacetime-algebra-and-relative-spacetime-split.md) $C\ell(1, 3)$ ($\gamma_0^2 = +1$, $\gamma_k^2 = -1$), with the reciprocal frame $\gamma^0 = \gamma_0$, $\gamma^k = -\gamma_k$ for $k = 1, 2, 3$. Let $\sigma_3 = \gamma_3 \gamma_0$ and $I = \gamma_0 \gamma_1 \gamma_2 \gamma_3$, so that the spin bivector satisfies $I \sigma_3 = \gamma_2 \gamma_1$ and $(I \sigma_3)^2 = -1$. The [vector derivative](../geometric-algebra-and-calculus/vector-derivative-and-multivector-differential-identities.md) of a $C^1$ field $\psi$ with values in $C\ell(1, 3)$ is $\nabla \psi = \gamma^\mu \partial_\mu \psi = \gamma_0 \partial_0 \psi - \gamma_1 \partial_1 \psi - \gamma_2 \partial_2 \psi - \gamma_3 \partial_3 \psi$.

Fix the standard $4 \times 4$ complex Dirac matrix representation: the homomorphism of real algebras $M : C\ell(1, 3) \to M_4(\mathbb{C})$ with $M(\gamma_0) = \operatorname{diag}(1, 1, -1, -1)$ and

$$
M(\gamma_1) = \begin{pmatrix} 0 & 0 & 0 & 1 \\ 0 & 0 & 1 & 0 \\ 0 & -1 & 0 & 0 \\ -1 & 0 & 0 & 0 \end{pmatrix}, \qquad
M(\gamma_2) = \begin{pmatrix} 0 & 0 & 0 & -i \\ 0 & 0 & i & 0 \\ 0 & i & 0 & 0 \\ -i & 0 & 0 & 0 \end{pmatrix}, \qquad
M(\gamma_3) = \begin{pmatrix} 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & -1 \\ -1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \end{pmatrix} .
$$

Fix also the reference column spinor $u_0 = (1, 0, 0, 0)^{\mathsf{T}} \in \mathbb{C}^4$, which satisfies $M(\gamma_0) u_0 = u_0$ and $M(I \sigma_3) u_0 = M(\gamma_2 \gamma_1) u_0 = i u_0$.

**Theorem (Dirac–Hestenes equivalence; Hestenes 1967).**

1. **Real-linear isomorphism of spinor spaces:** The map $\Phi : C\ell^+(1, 3) \to \mathbb{C}^4$, $\Phi(\psi) = M(\psi) u_0$, is an $\mathbb{R}$-linear bijection. It intertwines left multiplication by $C\ell^+(1, 3)$ with the action of the matrices, $\Phi(a \psi) = M(a) \Phi(\psi)$ for all $a, \psi \in C\ell^+(1, 3)$, and it identifies right multiplication $\psi \mapsto \psi I \sigma_3$ with scalar multiplication $\Psi \mapsto i \Psi$ in $\mathbb{C}^4$.
2. **Equivalence of Dirac equations:** A $C^1$ even multivector field $\psi : U \to C\ell^+(1, 3)$ solves the **Dirac–Hestenes equation**

$$
\nabla \psi\, I \sigma_3 - e A \psi = m \psi \gamma_0
$$

if and only if $\Psi = \Phi(\psi) : U \to \mathbb{C}^4$ solves the complex matrix Dirac equation

$$
\bigl(i \gamma^\mu \partial_\mu - e \gamma^\mu A_\mu - m\bigr)\Psi = 0,
$$

in which $\gamma^\mu$ stands for the matrix $M(\gamma^\mu)$, so that $\gamma^\mu A_\mu$ stands for $M(A)$. The two equations are equivalent at each point of $U$.

## Remarks

See [Two-spinor form of the Dirac equation](../../../../Physics/relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/two-spinor-dirac-equation.md).

The source's claims beyond the statement above. Since $\mathrm{Spin}^+(1, 3)$ lies in $C\ell^+(1, 3)$, the map $\Phi$ also intertwines the action of $\mathrm{Spin}^+(1, 3)$ by left multiplication with its action on $\mathbb{C}^4$ through $M$.

## Proof sketch

*The representation.* For a vector $v = v^\mu \gamma_\mu$ the matrix $v^\mu M(\gamma_\mu)$ has the square $\bigl((v^0)^2 - (v^1)^2 - (v^2)^2 - (v^3)^2\bigr) \cdot 1$. So the matrices above define $M$ on the Clifford algebra.

*Part 1.* The formula for $\Phi(a \psi)$ holds because $M$ is multiplicative. Since $M(I \sigma_3) u_0 = i u_0$ and $M(\psi)$ is complex linear, $\Phi(\psi I \sigma_3) = i \Phi(\psi)$. The elements $1$, $\gamma_3 \gamma_1$, $\gamma_0 \gamma_3$ and $\gamma_0 \gamma_1$ have the images $e_1, e_2, e_3, e_4$ under $\Phi$, and their products with $I \sigma_3$ on the right have the images $i e_1, i e_2, i e_3, i e_4$. So $\Phi$ is surjective. Both spaces have real dimension $8$, so $\Phi$ is bijective.

*Part 2.* Let $\kappa(a) = M(a) u_0$ for every $a \in C\ell(1, 3)$. The map $\kappa$ is injective on the odd elements: $a \mapsto a \gamma_0$ maps them bijectively onto the even ones, and $\kappa(a \gamma_0) = \kappa(a)$, because $M(\gamma_0) u_0 = u_0$. At each point of $U$ both sides of the Dirac–Hestenes equation are odd. So the equation holds there if and only if the two sides have the same image under $\kappa$. The map $\Phi$ is linear, so $\partial_\mu \Psi = \Phi(\partial_\mu \psi)$. Hence the images of $\nabla \psi\, I \sigma_3$, $A \psi$ and $\psi \gamma_0$ are $i M(\gamma^\mu) \partial_\mu \Psi$, $M(A) \Psi$ and $\Psi$, and the equation between the images is the matrix Dirac equation.

## Sources

- D. Hestenes, [*Real spinor fields*](https://doi.org/10.1063/1.1705279), Journal of Mathematical Physics 8 (1967), 798–808.
- D. Hestenes, [*Space-Time Algebra*](https://doi.org/10.1007/978-3-319-18413-5), 2nd ed., Birkhäuser / Springer, 2015, Ch. 3 (Dirac Fields).
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 8, §§8.2–8.3 (pp. 278–287).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 10 (pp. 135–151).
