# Exact evolution matrix for the system $x'=x+2y$, $y'=2x+y$

Let $A=\begin{pmatrix}1&2\\2&1\end{pmatrix}$. For every $t\in\mathbb R$, its evolution matrix is

$$E(t)=e^{tA}=\frac12\begin{pmatrix}e^{3t}+e^{-t}&e^{3t}-e^{-t}\\e^{3t}-e^{-t}&e^{3t}+e^{-t}\end{pmatrix}.$$

Call a pair $x,y:\mathbb R\to\mathbb R$ a solution if both functions are differentiable at every real $t$ and satisfy $x'(t)=x(t)+2y(t)$ and $y'(t)=2x(t)+y(t)$. The pair is a solution if and only if

$$\begin{pmatrix}x(t)\\y(t)\end{pmatrix}=E(t)\begin{pmatrix}x(0)\\y(0)\end{pmatrix}\qquad\text{for every }t\in\mathbb R.$$

In particular, the pair is a solution with $x(0)=4$ and $y(0)=2$ if and only if $x(t)=3e^{3t}+e^{-t}$ and $y(t)=3e^{3t}-e^{-t}$ for every $t\in\mathbb R$.

## Proof sketch

The proof uses:

- [The matrix exponential is a standard matrix function](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/trace-exponential/exp-smul-eq-cfc.md): diagonalizing this symmetric matrix in the directions $(1,1)$ and $(1,-1)$ exponentiates the eigenvalues $3$ and $-1$ separately.
- The matrix-exponential identity behind the [Kolmogorov backward equation](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md) gives $E'=AE$ without requiring $A$ to be a rate matrix.
- The same normalization as in [Transition function at time zero is the identity](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-zero.md) follows here from $E(0)=e^{0A}=I$.
- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the normalized solution matrix acts on the initial column.

## Remarks

The statement uses:

- [Transition semigroup of a continuous-time Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md): only the definition of $e^{tA}$ for a real square matrix is used, not a rate-matrix hypothesis.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.8.3, Example 3.8.1, pp. 172–173 (system, diagonalization, exponential and solution from the given initial state); §3.8.1, Theorem 3.8.1, p. 169, on the solution matrix.
