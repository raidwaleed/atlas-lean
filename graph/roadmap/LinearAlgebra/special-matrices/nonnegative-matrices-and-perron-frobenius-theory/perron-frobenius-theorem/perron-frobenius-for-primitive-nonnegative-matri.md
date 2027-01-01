# Perron–Frobenius theorem for primitive nonnegative matrices

Let $M$ be a real square matrix indexed by a nonempty finite set. Assume $M$ is primitive: its entries are nonnegative and some power $M^k$, with $k\ge1$, has strictly positive entries. Let $r$ be the spectral radius of its [complexification](to-complex-matrix.md).

Then $r>0$, and there are strictly positive real vectors $u$ and $v$ satisfying

$$Mu=ru,\qquad v^{\mathsf T}M=rv^{\mathsf T},\qquad \sum_i u_i=1,\qquad v^{\mathsf T}u=1.$$

The eigenvalue $r$ has algebraic multiplicity one in the characteristic polynomial of the complexification. Every other complex eigenvalue $\mu$ satisfies $|\mu|<r$. With the normalizations above,

$$r^{-j}M^j\longrightarrow uv^{\mathsf T}\qquad (j\to\infty).$$

Convergence is entrywise, equivalently in any matrix norm in this finite-dimensional space. No stochasticity or diagonalizability is required. Matrices of order one are included; the empty index set is excluded.

## Proof sketch

Argument given here; not taken from the source.

**Positive eigenvectors and matching eigenvalues.** Each entry of $M^k$
is a sum of nonnegative products along length-$k$ paths. Its positivity
supplies a positive path between every pair of indices, so $M$ is
irreducible and nonzero. The same applies to $M^{\mathsf T}$.
Apply the irreducible theorem to both. If their positive eigenvalues are
$r$ and $s$, their positive eigenvectors have $v^{\mathsf T}u>0$, and
$r v^{\mathsf T}u=v^{\mathsf T}Mu=s v^{\mathsf T}u$, so $s=r$.
Rescale $u$ and then $v$ to obtain the two displayed normalizations.
The irreducible theorem bounds every complex eigenvalue in modulus by
$r$; since $r$ itself is an eigenvalue, it is the spectral radius.

**Power convergence by stochastic conjugation.** Let $D$ be the diagonal
matrix with diagonal $u$. It is invertible. Set

$$P=r^{-1}D^{-1}MD,\qquad P_{ij}=\frac{M_{ij}u_j}{r u_i},
\qquad \pi_i=u_i v_i.$$

The eigenvector equations show that $P$ is nonnegative with row sums
one, $\pi_i>0$, $\sum_i\pi_i=1$, and $\pi^{\mathsf T}P=\pi^{\mathsf T}$.
Moreover $(P^k)_{ij}=(M^k)_{ij}u_j/(r^k u_i)>0$.
All hypotheses of the linked stochastic convergence theorem therefore
hold. It gives $(P^n)_{ij}\to\pi_j$. Conjugating back yields
$r^{-n}(M^n)_{ij}\to u_i\pi_j/u_j=u_i v_j$.
This uses a canonical convergence theorem with its full hypotheses,
rather than an unstated spectral-radius-to-power-limit step.

**Simplicity and strict dominance.** Write $\Pi=uv^{\mathsf T}$.
The real entrywise limit also acts on complex vectors.
If $M_{\mathbb C}z=rz$, then $r^{-n}M_{\mathbb C}^nz=z$ for all $n$,
so the limit gives $z=\Pi z$. Thus the complex $r$-eigenspace is exactly
$\mathbb C u$.
Writing $S$ for the index set, the decomposition
$\mathbb C^S=\mathbb C u\oplus W$, $W=\ker v^{\mathsf T}$, is invariant
under $M_{\mathbb C}$. Its restriction $B$ to $W$ has no eigenvalue $r$:
such an eigenvector would be a multiple of $u$ in $W$, hence zero.
The characteristic polynomial factors as
$(T-r)\det(TI_W-B)$, whose second factor is nonzero at $r$.
This proves algebraic, not merely geometric, simplicity, including when
$W$ is zero-dimensional.

Finally suppose $M_{\mathbb C}z=\mu z$ with $z\ne0$, $\mu\ne r$ and
$|\mu|=r$. Pairing with $v$ gives $v^{\mathsf T}z=0$, so the power limit
would give $(\mu/r)^n z\to\Pi z=0$. Its norm is constantly $\lVert z\rVert>0$,
a contradiction. Together with the already established modulus bound,
this proves strict dominance. This argument does not assume that the
restriction $B$ is diagonalizable.

## Related topics

- [Perron–Frobenius theorem for irreducible nonnegative matrices](perron-frobenius-2.md)
- [Power convergence for primitive stochastic matrices](../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)

## Sources

- H. Cheriyath and N. Agarwal, *On the Perron root and eigenvectors associated with a subshift of finite type*, *Linear Algebra and its Applications* 633 (2022), 42–70, §1, Perron–Frobenius theorem, p. 1 of [arXiv:2005.03282v6](https://arxiv.org/pdf/2005.03282v6), for positivity, simplicity, strict dominance and the power limit with $v^{\mathsf T}u=1$. The additional normalization $\sum_i u_i=1$ is derived here.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (1981), Chapter 1.
