# Dixmier's approximation theorem for von Neumann algebras

Let $M$ be a [von Neumann algebra](concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md) on a complex Hilbert space, and let $Z$ be its centre, the set of the elements of $M$ that commute with every element of $M$. For $x \in M$ let $K(x)$ be the closure, in the operator norm, of the convex hull of

$$
\{ u x u^* : u \in M, \ u^* u = u u^* = 1 \} .
$$

Then $K(x) \cap Z \ne \emptyset$ for every $x \in M$.

## Expansion

Let $\mathcal D$ be the set of the maps $\alpha : M \to M$ of the form $\alpha(y) = \sum_{i=1}^n t_i u_i y u_i^*$ with $n \ge 1$, $t_i \ge 0$, $\sum_i t_i = 1$ and unitary $u_i \in M$. A composition of two such maps is in $\mathcal D$. For $\alpha \in \mathcal D$ we have $\|\alpha(y)\| \le \|y\|$, $\alpha(y^*) = \alpha(y)^*$ and $\alpha(c) = c$ for $c \in Z$.

*Step 1: for every self-adjoint $a \in M$ there are $\alpha \in \mathcal D$ and a self-adjoint $c \in Z$ with $\|\alpha(a) - c\| \le \frac34 \|a\|$.* For $a = 0$ take $c = 0$. Otherwise, after scaling, we may take $\|a\| = 1$. Let $a = a^+ - a^-$ with $a^\pm = (|a| \pm a)/2$, let $p$ be the projection onto the kernel of $a^-$, and put $q = 1 - p$. This kernel is invariant under the commutant of $M$, so $p \in M$. Since $a^- a^+ = 0$, we get $0 \le a^+ \le p$ and $0 \le a^- \le q$, hence

$$
-q \le a \le p .
$$

By the comparison theorem there are a central projection $z$ of $M$ and $v, w \in M$ such that $v^* v = z q$, $p_1 = v v^*$ is a projection with $p_1 \le z p$, $w^* w = (1 - z) p$, and $q_1 = w w^*$ is a projection with $q_1 \le (1 - z) q$. The four projections $z q$, $p_1$, $(1 - z) p$ and $q_1$ are pairwise orthogonal. Let $g$ be $1$ minus their sum, and put

$$
u = v + v^* + w + w^* + g .
$$

Then $u = u^*$ and $u^2 = 1$. Conjugation by $u$ exchanges $z q$ and $p_1$, exchanges $(1 - z) p$ and $q_1$, and fixes $z p - p_1$ and $(1 - z) q - q_1$, which are below $g$. Put $b = \frac12 (a + u a u^*)$. From $-z q \le z a \le z p$ we get $-p_1 \le z u a u^* \le z q + z p - p_1 = z - p_1$, so

$$
- \tfrac12 z \le - \tfrac12 (z q + p_1) \le z b \le \tfrac12 (z p + z - p_1) \le z .
$$

From $-(1 - z) q \le (1 - z) a \le (1 - z) p$ we get in the same way $-(1 - z) \le (1 - z) b \le \frac12 ((1 - z) p + q_1) \le \frac12 (1 - z)$. With $c = \frac14 z - \frac14 (1 - z)$ this gives $-\frac34 \le b - c \le \frac34$, that is, $\|b - c\| \le \frac34$.

*Step 2: for every self-adjoint $a \in M$ and $\varepsilon > 0$ there are $\alpha \in \mathcal D$ and a self-adjoint $c \in Z$ with $\|\alpha(a) - c\| \le \varepsilon$.* For $n = 0$ take $\alpha = \mathrm{id}$ and $c = 0$. If $\alpha(a) - c$ has been found with norm at most $(3/4)^n \|a\|$, apply step 1 to it. This gives $\beta \in \mathcal D$ and $d \in Z$ such that $\beta(\alpha(a) - c) - d = (\beta \alpha)(a) - (c + d)$ has norm at most $(3/4)^{n+1} \|a\|$.

*Step 3: the same for every $x \in M$, with $c \in Z$ that need not be self-adjoint.* Write $x = a + i b$ with self-adjoint $a, b \in M$. Choose $\alpha \in \mathcal D$ and $c \in Z$ with $\|\alpha(a) - c\| \le \varepsilon/2$, and then $\beta \in \mathcal D$ and $d \in Z$ with $\|\beta(\alpha(b)) - d\| \le \varepsilon/2$. Since $\beta(\alpha(a)) - c = \beta(\alpha(a) - c)$, the norm of $(\beta \alpha)(x) - (c + i d)$ is at most $\varepsilon$.

*Step 4: the theorem.* Put $x_0 = x$. By step 3 there are, for $n = 1, 2, \dots$, maps $\beta_n \in \mathcal D$ and $c_n \in Z$ such that $x_n = \beta_n(x_{n-1})$ satisfies $\|x_n - c_n\| \le 2^{-n}$. Then $\|x_{n+1} - c_n\| = \|\beta_{n+1}(x_n - c_n)\| \le 2^{-n}$, so $\|x_{n+1} - x_n\| \le 2^{1-n}$. Hence $(x_n)$ converges in norm, and $(c_n)$ has the same limit. The limit is in $K(x)$, because each $x_n$ is in the convex hull, and in $Z$, because $Z$ is closed in norm.

This is the proof, and it is not part of the statement.

- Source-check: look in Dixmier's book for the approximation theorem, compare the statement with it and give the place.

## Depends on

- [A star subalgebra equal to its double commutant](concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)

## Proof depends on

- [Comparison theorem for projections in a von Neumann algebra](comparison-theorem-for-projections.md)
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Sources

- J. Dixmier, *Les algèbres d'opérateurs dans l'espace hilbertien (algèbres de von Neumann)*, Gauthier-Villars, 1957 (not read; unverified).
