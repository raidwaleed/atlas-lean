# Integer linear drift witnesses and exact margin tests

Let $d \ge 1$ be an integer and let $p(\Lambda,\Delta)$ be the rational transition table
of a constrained homogeneous random walk on $\mathbb Z_+^d$. For $w \in \mathbb R^d$ and
a state $z$ with support $\Lambda = \{i : z_i > 0\}$, let $D_\Lambda(w)$ denote the
mean one-step change of $w^{\mathsf T}z$ on that face:

$$
D_\Lambda(w) = \sum_{\Delta \in \{-1,0,1\}^d} p(\Lambda,\Delta)\,w^{\mathsf T}\Delta.
$$

If the walk has a linear Lyapunov function with nonnegative real weights, it also
has one with nonnegative integer weights.

Given the table and an integer vector $v \in \mathbb Z^d$, it is decidable whether $v$
specifies a linear Lyapunov function. The criterion is that $v$ be coordinatewise
nonnegative and $\max_{\Lambda \ne \varnothing}D_\Lambda(v)<0$. When the test succeeds,
the largest admissible margin **for this vector** is the computable positive rational
number

$$
\gamma_{\max}(v) = -\max_{\varnothing \ne \Lambda \subseteq \{1,\ldots,d\}} D_\Lambda(v).
$$

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)
- [Uniform linear drift outside the origin](uniform-linear-drift-outside-the-origin.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Archimedean property](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/the-archimedean-property/statement.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)

## Sources

- The integer witness and the test for a given vector are derived here. For the definition of a linear Lyapunov function: D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 3, in the numbering of arXiv:math/0204268v1 (not read; unverified).
