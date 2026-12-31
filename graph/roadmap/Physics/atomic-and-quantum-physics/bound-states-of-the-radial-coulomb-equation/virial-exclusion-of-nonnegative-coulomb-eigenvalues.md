# Virial theorem exclusion of nonnegative Coulomb eigenvalues

Let $H = H_0 + V$ on $L^2(\mathbb{R}^n)$ where $H_0 = -\Delta$ is the free Schrödinger operator and $V$ is symmetric, relatively bounded with respect to $H_0$, and homogeneous of degree $-1$ under the unitary dilation group $U(s)\psi(x) = e^{-ns/2}\psi(e^{-s}x)$, meaning $U(-s) V U(s) = e^{-s} V$ for every $s \in \mathbb{R}$. Then every normalized eigenfunction $\psi$ of $H$ with eigenvalue $\lambda \in \mathbb{R}$ satisfies

$$
\lambda = -\langle \psi, H_0 \psi \rangle = \frac{1}{2} \langle \psi, V \psi \rangle.
$$

In particular, every eigenvalue $\lambda$ of $H$ is strictly negative.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Energy balance for a degree-minus-one potential](../dilations-and-the-hydrogen-virial-identity/energy-balance-for-a-degree-minus-one-potential.md): the same statement. For $H=H_0+V$ on $D(H_0)=H^2(\mathbb R^n)$ with $H_0=-\Delta$, $V$ symmetric and relatively $H_0$-bounded and $U(-s)VU(s)=e^{-s}V$, every eigenfunction $\psi\in D(H)$ with $\|\psi\|_2=1$ satisfies $\lambda=-T_\psi=\frac12V_\psi<0$.
- [Schrödinger sums with a degree-minus-one perturbation](../dilations-and-the-hydrogen-virial-identity/schrodinger-sums-with-a-degree-minus-one-perturbation.md): its setting matches this node's hypotheses one by one. Relative boundedness gives $D(H_0)\subseteq D(V)$, so $H=H_0+V$ is taken on $D(H_0)$ as here; symmetry and the degree-minus-one identity are stated in the same form; and $T_\psi=\langle\psi,H_0\psi\rangle$, $V_\psi=\langle\psi,V\psi\rangle$, so the two conclusions read identically.
- [Normalized spatial dilation](../dilations-and-the-hydrogen-virial-identity/normalized-spatial-dilation.md): the dilation $(U(s)\psi)(x)=e^{-ns/2}\psi(e^{-s}x)$ is the one used in this node's statement, so the homogeneity hypotheses agree.

## Expansion

- Formalize the statement, derived here.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=271), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §10.2, p. 259, Theorem 10.4, (10.8)–(10.13).
