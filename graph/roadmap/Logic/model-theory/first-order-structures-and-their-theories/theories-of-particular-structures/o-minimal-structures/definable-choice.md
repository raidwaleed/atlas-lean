# Definable choice in o-minimal expansions of ordered fields

Let $\mathcal K = (K, <, +, \cdot, \dots)$ be an [o-minimal](../../../wilkie-s-conjecture/real-exponential-field/o-minimal-definably-complete-and-baire-structures.md) expansion of an ordered field. Definable means definable in $\mathcal K$ with parameters from $K$. Let $m, n \ge 1$ be integers, let $S \subseteq K^m \times K^n$ be a definable set, and for $t \in K^m$ put $S_t = \{x \in K^n : (t, x) \in S\}$. Let $T = \{t \in K^m : S_t \ne \emptyset\}$.

Then there is a definable function $f \colon T \to K^n$, that is, a function whose graph is a definable subset of $K^m \times K^n$, such that

$$
f(t) \in S_t \quad \text{for all } t \in T, \qquad f(t) = f(t') \quad \text{for all } t, t' \in T \text{ with } S_t = S_{t'}.
$$

## Expansion

Let first $n = 1$. By o-minimality a nonempty definable set $X \subseteq K$ is a finite union of points and open intervals. If $X$ has a least element, choose it. If not, let $c \in K \cup \{-\infty\}$ be the infimum of $X$ and let $d \in K \cup \{+\infty\}$ be the largest $d$ with $(c, d) \subseteq X$; this interval is not empty. Choose the midpoint of $(c, d)$ if both ends are in $K$, and choose $c + 1$, $d - 1$ or $0$ if only $c$ is in $K$, only $d$ is in $K$, or neither is. This choice depends only on $X$, and it is given by one formula for all sets $S_t$. For larger $n$ one chooses the first coordinate in this way, from the projection of $S_t$ to the first coordinate, and then the other coordinates by induction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in van den Dries's book for definable choice, compare the statement and the assumptions on the structure with it and give the place.

## Depends on

- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](../../../wilkie-s-conjecture/real-exponential-field/o-minimal-definably-complete-and-baire-structures.md), for o-minimal structures

## Proof depends on

None.

## Related topics

- [Definable closure as an elementary substructure and prime model in o-minimal structures](../../../wilkie-s-conjecture/real-exponential-field/definable-closure-elementary-substructure-and-prime-model.md)

## Sources

- L. van den Dries, *Tame Topology and O-minimal Structures*, London Mathematical Society Lecture Note Series 248, Cambridge University Press, 1998 (not read; unverified).
