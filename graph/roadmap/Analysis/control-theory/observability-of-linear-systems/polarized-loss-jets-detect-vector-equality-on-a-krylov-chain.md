# Polarized loss jets detect vector equality on a Krylov chain

Let $H$ be a bounded self-adjoint operator on a complex Hilbert space $\mathcal H$ with inner product linear
in the second argument. Write $ab^*$ for $x\mapsto a\langle b,x\rangle$. A nonzero vector $v$ specifies a
rank-one loss $P=vv^*$, the orthogonal projection onto its line multiplied by $\|v\|^2$.
Put $G=-iH-P/2$. For each labeled input $x\in\mathcal H$ the record is the remaining squared norm

$$
q_t(x)=\|e^{tG}x\|^2,\qquad e^{tG}=\sum_{n=0}^{\infty}\frac{t^nG^n}{n!},\qquad t\ge 0.
$$

The series converges in operator norm. There is no projection back onto $x$ at readout. The jet through order
$N$ consists of the right derivatives $r_j(x)=\left.\partial_t^j q_t(x)\right|_{t=0+}$ for $0\le j\le N$
and every $x$, including the value for $j=0$.

Polarization determines unique bounded self-adjoint operators $S_j$ with $r_j(x)=\langle x,S_jx\rangle$.
For $[A,B]=AB-BA$ they satisfy

$$
\begin{aligned}
q_t(x)&=\sum_{j=0}^{\infty}\frac{t^j}{j!}\langle x,S_jx\rangle,\qquad S_0=I,\quad S_1=-P,\\
S_{j+1}&=i[H,S_j]-\tfrac12(PS_j+S_jP)\qquad(j\ge 0).
\end{aligned}
$$

Thus the first derivative recovers $P$, including the strength $\|v\|^2$, and determines $v$ only up to a
factor of modulus one. Write $u_k=H^k v$ for $k\ge 0$. For $k\ge 1$ the rank-one expansion has the form

$$
S_{k+1}=-(i^k)u_kv^*-\overline{i^k}vu_k^*+R_k,\qquad
R_k\in\operatorname{span}_{\mathbb C}\{u_r u_s^*:0\le r,s\lt k\}.
$$

Compare a second bounded self-adjoint Hamiltonian $K$ and loss $Q=ww^*$ with $w\ne0$ on the same space.
For every integer $N\ge2$, the two jets agree through order $N$ **if and only if** $Q=P$ and there is a
single real number $c$ such that

$$
(K-H)u=cu\qquad\text{for all }u\in\operatorname{span}_{\mathbb C}\{u_0,\ldots,u_{N-2}\}.
$$

This is equality of vectors in $\mathcal H$, not just equality after projection onto the indicated Krylov subspace.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md), for the normalized loss direction
- [Flow of a bounded linear operator](../../ordinary-differential-equations/one-parameter-groups-of-matrices/linear-flow.md), with real time

## Proof depends on

- [Recovering a mixed inner product from diagonal values](../../hilbert-spaces/vector-identities-and-inequalities/complex-polarization-of-a-linear-operator/recovering-a-mixed-inner-product-from-diagonal-v.md)
- [Splitting the exponential series](../../ordinary-differential-equations/one-parameter-groups-of-matrices/exp-smul-eq-sum-add.md)
- [Derivative of the exponential curve in a Banach algebra](../../ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=77),
  American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §2.1, (2.11)–(2.12), printed p. 65 (not read; unverified),
  for the generator and Schrödinger equation in the loss-free case, and Problem 0.22, (0.55), printed p. 25 (not read; unverified),
  for polarization of a sesquilinear form.
- The loss recursion, rank-one expansion, and criterion for equality of jets are derived here.
