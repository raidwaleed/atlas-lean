# Uniform linear drift outside the origin

Let $d \ge 1$ be an integer. Consider a constrained homogeneous random walk on
$\mathbb Z_+^d$, the set of nonnegative integer vectors. At $z \in \mathbb Z_+^d$ the support is
$\Lambda = \{i : z_i > 0\}$. The walk adds an increment $\Delta \in \{-1,0,1\}^d$
with probability $p(\Lambda,\Delta)$. Each row of this table consists of nonnegative
rationals summing to one and assigns zero mass to steps that leave the orthant.

For $w \in \mathbb R^d$, write $D_\Lambda(w)$ for the expected one-step change of
$V_w(z)=w^{\mathsf T}z$ on the face with support $\Lambda$:

$$
D_\Lambda(w) = \sum_{\Delta \in \{-1,0,1\}^d} p(\Lambda,\Delta)\,w^{\mathsf T}\Delta.
$$

A *linear Lyapunov function* for the walk is specified by a vector $w$ with all
$w_i \ge 0$ for which a single real margin $\gamma > 0$ satisfies

$$
D_\Lambda(w) \le -\gamma \qquad
\text{for every nonempty } \Lambda \subseteq \{1,\ldots,d\}.
$$

There is no drift requirement at the origin, whose support is empty.

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)

## Proof depends on

None.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 3, in the numbering of arXiv:math/0204268v1 (not read; unverified), for linear Lyapunov functions.
