# Monotonicity theorem for o-minimal structures

Let $\mathcal M = (M, <, \dots)$ be an [o-minimal structure](../../../wilkie-s-conjecture/real-exponential-field/o-minimal-definably-complete-and-baire-structures.md) whose order $(M, <)$ is a nonempty dense linear order without a least and without a greatest element. Definable means definable in $\mathcal M$ with parameters from $M$, and $M$ has the order topology. Let $a < b$ be elements of $M \cup \{-\infty, +\infty\}$ and let $f \colon (a, b) \to M$ be a definable function, that is, a function whose graph is a definable subset of $M^2$.

Then there are an integer $k \ge 1$ and elements $a = a_0 < a_1 < \dots < a_k = b$, with $a_1, \dots, a_{k-1}$ in $M$, such that for every $i$ with $0 \le i < k$ the restriction of $f$ to the interval $(a_i, a_{i+1})$ is either constant, or strictly increasing and continuous, or strictly decreasing and continuous.

## Expansion

By o-minimality every infinite definable subset of $M$ contains an open interval. Let $I \subseteq (a, b)$ be an open interval. If a fibre of $f|_I$ is infinite, then $f$ is constant on a smaller interval. Otherwise $f(I)$ is infinite, so it contains an interval $J$, and $f$ is injective on the infinite definable set of the least elements of the fibres over the points of $J$, hence on a smaller interval. Suppose now that $f$ is injective on $I$. For each $x \in I$ either $f(y) < f(x)$ for all $y > x$ close to $x$ or $f(y) > f(x)$ for all these $y$, and the same alternative holds on the left of $x$. So on a smaller interval one of the four combinations holds at every point. In two of the four cases $f$ is strictly monotone there. In the other two cases $f$ would have a strict local minimum at every point, or a strict local maximum at every point, and one shows that this is impossible. A strictly monotone $f$ on an interval is continuous on a smaller one, because its image contains an interval. So the definable set of the points of $(a, b)$ that have no neighbourhood on which $f$ is constant or strictly monotone and continuous contains no interval, and it is finite. Between consecutive points of this set and of finitely many further points the local behaviour is of one kind, and it extends to the whole interval. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in van den Dries's book for the monotonicity theorem, compare the statement with it and give the place.

## Depends on

- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](../../../wilkie-s-conjecture/real-exponential-field/o-minimal-definably-complete-and-baire-structures.md), for o-minimal structures
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

None.

## Sources

- L. van den Dries, *Tame Topology and O-minimal Structures*, London Mathematical Society Lecture Note Series 248, Cambridge University Press, 1998 (not read; unverified).
- A. Pillay and C. Steinhorn, "Definable sets in ordered structures. I", *Transactions of the American Mathematical Society* 295 (1986), 565–592 (not read; unverified).
