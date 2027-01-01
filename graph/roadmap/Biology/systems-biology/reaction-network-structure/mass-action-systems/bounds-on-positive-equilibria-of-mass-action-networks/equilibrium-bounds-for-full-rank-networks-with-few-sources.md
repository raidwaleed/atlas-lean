# Equilibrium bounds for full-rank mass-action networks with few sources

Let a reaction network have $n$ species and finitely many reactions $a_j \to b_j$ with $a_j, b_j \in \mathbb{Z}^n_{\ge 0}$, $j = 1, \dots, m$; reactions may be repeated, and reactions $a \to a$ are allowed. Its *stoichiometric matrix* $\Gamma$ is the $n \times m$ matrix with the columns $b_j - a_j$. Assume that $\Gamma$ has rank $n$. The *sources* of the network are its distinct reactant complexes $a_j$, each counted once.

For rate constants $\kappa \in \mathbb{R}^m_{>0}$ let $E_\kappa$ be the set of the positive equilibria of the mass-action system, that is, of the $x \in \mathbb{R}^n_{>0}$ at which the vector field

$$
f_\kappa(x) = \sum_{j=1}^m \kappa_j\, x^{a_j} (b_j - a_j), \qquad x^a = \prod_{i=1}^n x_i^{a_i},
$$

vanishes. A point $x \in E_\kappa$ is *nondegenerate* when the Jacobian matrix of $f_\kappa$ at $x$ is invertible, and *degenerate* otherwise.

1. If the network has at most $n + 1$ sources, then for every $\kappa \in \mathbb{R}^m_{>0}$ exactly one of the following holds: $E_\kappa$ is empty; $E_\kappa$ consists of one point, which is nondegenerate; $E_\kappa$ is uncountable and all its points are degenerate.
2. If the network has at most $n + 2$ sources and is *dynamically nontrivial*, that is, $\Gamma v = 0$ for some $v \in \mathbb{R}^m_{>0}$, then for every $\kappa \in \mathbb{R}^m_{>0}$ at most $n + 1$ points of $E_\kappa$ are nondegenerate.

See [Equilibrium bounds for networks with as many reactions as species and rank one less](equilibrium-bounds-for-corank-one-networks.md) for networks that do not have full rank.

## Remarks

The set $E_\kappa$ is closed in $\mathbb{R}^n_{>0}$, so when it is uncountable it has the cardinality of the continuum. Since $\Gamma$ has rank $n$, the whole orthant $\mathbb{R}^n_{>0}$ is one positive stoichiometric class, and the bounds count the equilibria in it. These remarks are not part of the formal statement.

## Proof sketch

For $n = 0$ the set $E_\kappa$ is a single nondegenerate point. Let $n \ge 1$, and let $\sigma_1, \dots, \sigma_s$ be the sources, $A$ the $s \times n$ matrix with the rows $\sigma_l$, and $W$ the $n \times s$ matrix whose $l$th column is the sum of $\kappa_j (b_j - a_j)$ over the $j$ with $a_j = \sigma_l$. The positive equilibria are the $x \in \mathbb{R}^n_{>0}$ with $W x^A = 0$, where $x^A = \exp(A \log x)$ is the vector of the monomials $x^{\sigma_l}$, and the Jacobian at $x$ is $W \operatorname{diag}(x^A)\, A \operatorname{diag}(x)^{-1}$. Let $\mathbf 1 \in \mathbb{R}^s$ be the vector with all entries $1$.

1. Let $s \le n + 1$ and $E_\kappa \ne \emptyset$.
    - If $A \nu \in \mathbb{R} \mathbf 1$ for some $\nu \ne 0$, then $E_\kappa$ contains with $x$ the whole curve $t \mapsto (x_i e^{t \nu_i})_i$. So $E_\kappa$ is uncountable, and all its points are degenerate, since the Jacobian kills the tangent vector of the curve.
    - Otherwise $A$ has rank $n$ and $\mathbf 1 \notin \operatorname{im} A$, so $s = n + 1$ and $\mathbb{R}^s = \operatorname{im} A \oplus \mathbb{R} \mathbf 1$. The set $M$ of the vectors $\log u$, for positive $u \in \ker W$, is a manifold of dimension $s - \operatorname{rank} W \ge 1$ that is invariant under translations along $\mathbf 1$, and $x \mapsto A \log x$ maps $E_\kappa$ bijectively onto $M \cap \operatorname{im} A$, which has one point in each line of $M$ parallel to $\mathbf 1$. If $\operatorname{rank} W = n$, then $M$ is a single line, there is one equilibrium, and it is nondegenerate: a vector $v$ in the kernel of the Jacobian has $A \operatorname{diag}(x)^{-1} v \in \mathbb{R} \mathbf 1$, so $v = 0$. If $\operatorname{rank} W < n$, then $M$ has dimension at least $2$, so $E_\kappa$ is uncountable, and all Jacobians are singular.
2. The equations $W x^A = 0$ form a system of $n$ polynomial equations in $n$ variables in which at most $n + 2$ monomials occur. Such a system has at most $n + 1$ nondegenerate positive solutions.

## Sources

- M. Banaji, E. Feliu, "Positive equilibria in mass action networks: geometry and bounds", *Journal of Mathematical Biology* 93(3) (2026), 37, Proposition 2.2, Corollary 4.20 and Theorem 4.24, <https://doi.org/10.1007/s00285-026-02429-8> (preprint arXiv:2409.06877).
