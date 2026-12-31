# Curve selection in o-minimal expansions of ordered fields

Let $\mathcal K = (K, <, +, \cdot, \dots)$ be an [o-minimal](../../../wilkie-s-conjecture/real-exponential-field/o-minimal-definably-complete-and-baire-structures.md) expansion of an ordered field. Definable means definable in $\mathcal K$ with parameters from $K$. Let $K$ have the order topology and $K^n$, for an integer $n \ge 1$, the product topology. Let $X \subseteq K^n$ be a definable set and let $a \in K^n$ be a point of the closure of $X$ that is not in $X$.

Then there are an element $\varepsilon > 0$ of $K$ and a definable, continuous and injective map $\gamma \colon (0, \varepsilon) \to X$ such that $\gamma(t)$ tends to $a$ as $t$ tends to $0$.

## Expansion

For $x \in K^n$ let $|x|$ be the largest of the absolute values of the coordinates of $x$. The set of the values $|x - a|$ with $x \in X$ is definable, consists of positive elements and has elements below every positive element of $K$. By o-minimality it contains an interval $(0, \delta)$ with $\delta > 0$. Definable choice gives a definable map $\gamma \colon (0, \delta) \to X$ with $|\gamma(t) - a| = t$ for all $t$. So $\gamma$ is injective, and $\gamma(t)$ tends to $a$ as $t$ tends to $0$. By the monotonicity theorem each coordinate of $\gamma$ is continuous on an interval $(0, \varepsilon)$ for a sufficiently small $\varepsilon > 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in van den Dries's book for curve selection, compare the statement and the assumptions on the structure with it and give the place.

## Depends on

- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](../../../wilkie-s-conjecture/real-exponential-field/o-minimal-definably-complete-and-baire-structures.md), for o-minimal structures
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Definable choice in o-minimal expansions of ordered fields](definable-choice.md)
- [Monotonicity theorem for o-minimal structures](monotonicity-theorem.md)

## Sources

- L. van den Dries, *Tame Topology and O-minimal Structures*, London Mathematical Society Lecture Note Series 248, Cambridge University Press, 1998 (not read; unverified).
