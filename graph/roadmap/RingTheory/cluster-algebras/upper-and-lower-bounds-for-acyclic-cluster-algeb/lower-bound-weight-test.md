# A Laurent weight test for exclusion from the lower bound

Let $\Sigma$ be a totally mutable BFZ seed of rank $n\ge 1$ over $D=\mathbb Z[\mathbb P]$, where $\mathbb P$ is a torsion-free abelian group. Write $x_1,\ldots,x_n$ for the initial cluster, $B$ for the exchange matrix and $L(\Sigma)$ for the lower bound over $D$.

For an integer $n\times n$ matrix $C=(c_{ij})$, a vector $u\in\mathbb Z^n$ and $1\le j\le n$, put

$$
M_j(C,u)=\min\left\{\sum_{i:\,c_{ij}>0} c_{ij}u_i,\ \sum_{i:\,c_{ij}<0}(-c_{ij})u_i\right\},
$$

with empty sums equal to zero. Choose $w\in\mathbb Z^n$ satisfying $0\le w_j\le M_j(B,w)$ for every $j$. For a nonzero Laurent polynomial $f$ in the initial cluster over $D$, let $\nu_w(f)$ be the minimum of $\sum_i a_iw_i$ over all exponent vectors $a\in\mathbb Z^n$ with nonzero coefficient in $f$.

Take any finite chain of seed mutations starting at $\Sigma$, including the empty chain. Start with $u=w$. At each mutation in direction $k$, using the matrix $C$ and vector $u$ just before that mutation, replace $u_k$ by $M_k(C,u)-u_k$ and leave the other entries unchanged.

For the final cluster $(z_1,\ldots,z_n)$ and final vector $u$, the minimum Laurent weight of $z_i$ is $\nu_w(z_i)=u_i$ for each $i$, whereas every nonzero $f\in L(\Sigma)$ satisfies $\nu_w(f)\ge 0$. In particular, $u_i<0$ implies $z_i\notin L(\Sigma)$.

## Depends on

- [Total mutability of a BFZ seed](total-mutability.md)
- [Mutation of a BFZ seed](mutation-of-a-bfz-seed.md)
- [The Laurent ring of a cluster over the coefficient group ring](cluster-laurent-ring.md)
- [The lower bound from one-step exchange variables](one-step-lower-bound.md)

## Proof depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [The cluster algebras lie between the bounds of each seed](bounds-sandwich-the-cluster-algebras.md)
- [The integer group ring of a torsion-free abelian group is a domain](../../../GroupTheory/group-rings/integral-group-ring-of-a-torsion-free-abelian-group.md)
- [Algebraically independent family](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md)

## Expansion

The prerequisites include multiplicativity of the lowest-weight parts of nonzero Laurent polynomials and noncancellation at equal weights in a BFZ exchange.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double Bruhat cells*, *Duke Mathematical Journal* 126 (2005), 1–52, in the numbering of arXiv:math/0305434v3, §1.1, (1.1)–(1.3), §1.2, Definition 1.3, and §1.3, Definition 1.10, for the seed, mutation and lower bound conventions.
- The weight test is derived here.
