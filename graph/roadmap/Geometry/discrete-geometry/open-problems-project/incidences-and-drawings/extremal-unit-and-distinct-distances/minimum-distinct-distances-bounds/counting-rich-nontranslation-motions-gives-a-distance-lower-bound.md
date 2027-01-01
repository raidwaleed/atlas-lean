# Counting rich nontranslation motions gives a distance lower bound

Let $P$ consist of $n \ge 2$ points in the Euclidean plane. Let $\Delta(P)$ count distinct
positive distances and let $Q(P)$ consist of all ordered quadruples $(a,b,c,d) \in P^4$
with $|a-b|=|c-d|>0$. The ordered pairs $(a,b)$ and $(c,d)$ need not be disjoint.

For an orientation-preserving rigid motion $g(z)=uz+v$ of the complex plane, where
$u,v \in \mathbb C$ and $|u|=1$, put $k_g = |P \cap g(P)|$. For each integer $k \ge 2$,
let $G_k$ be the set of such motions with $k_g \ge k$. The nontranslations in $G_k$
form the subset $G'_k$ given by $u \ne 1$. Translations include the identity. Their
contribution satisfies

$$
\sum_{g \in G_2 \setminus G'_2} k_g(k_g-1) \le n^2(n-1).
$$

Suppose $C>0$ is a real constant such that $|G'_k| \le Cn^3/k^2$ for every integer
$2 \le k \le n$. Then, with natural logarithms,

$$
|Q(P)| \le n^3(1+2C\log n),
\qquad
\Delta(P) \ge \frac{n}{4(1+2C\log n)}.
$$

If the hypothesis holds with the same $C>0$ for all such sets $P$, there is $c>0$ with
$\Delta(P)\ge c\,n/\log n$ for every set $P$ of $n\ge2$ points in the plane.

See [Distance set of a finite point set](../../../../part-01/distinct-and-unit-distances/distance-set.md) and [Number of distinct distances](../../../../part-01/distinct-and-unit-distances/distinct-distances.md) for $\Delta(P)$.

## Sources

- The bounds, including their constants, and the proof are derived here. For context:
  L. Guth and N. H. Katz, [*On the Erdős distinct distances problem in the plane*](https://doi.org/10.4007/annals.2015.181.1.2),
  *Annals of Mathematics* 181 (2015), 155–190, in the numbering of arXiv:1011.4105v3,
  §2, Propositions 2.2 and 2.5 (not read; unverified).
