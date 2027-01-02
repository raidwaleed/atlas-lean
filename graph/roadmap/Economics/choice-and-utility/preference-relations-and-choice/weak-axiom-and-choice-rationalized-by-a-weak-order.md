# Weak axiom and choice functions rationalized by a weak order

Let $X$ be a nonempty set, finite or infinite. Let $\mathcal{M}$ be a family of nonempty subsets of $X$, called menus, that contains every subset of $X$ with one, two or three elements; it may contain other nonempty subsets of $X$, finite or infinite. Let $C$ be a choice function on $\mathcal{M}$: it assigns to each menu $S \in \mathcal{M}$ a nonempty subset $C(S) \subseteq S$, which may have several elements.

Then the following conditions are equivalent.

1. $C$ is rationalized by a weak order: there is a complete and transitive relation $\succsim$ on $X$, that is, a [rational preference relation](preference.md), such that for every $S \in \mathcal{M}$

    $$
    C(S) = \{x \in S : x \succsim y \text{ for all } y \in S\}.
    $$

2. $C$ satisfies the weak axiom of revealed preference: if $S, T \in \mathcal{M}$, $x, y \in S \cap T$, $x \in C(S)$ and $y \in C(T)$, then $x \in C(T)$.
3. $C$ satisfies independence of irrelevant alternatives in the following form: if $S, T \in \mathcal{M}$, $S \subseteq T$ and $C(T) \cap S \ne \emptyset$, then $C(S) = C(T) \cap S$.

## Remarks

The page on [Sen's properties alpha and beta](../revealed-preference-tests/utility-and-revealed-preference-theorems/sen-alpha-beta-rationalizability.md) treats the case in which $X$ is finite and every nonempty subset of $X$ is a menu; its axiom WARP is condition 3, and in that case its part (i) contains the equivalence of conditions 1 and 3. [Richter's theorem](../revealed-preference-tests/utility-and-revealed-preference-theorems/richter-congruence-axiom.md) makes no assumption on which nonempty sets are menus, and replaces the weak axiom by the congruence axiom.

## Expansion

The relation is read off from the menus with one or two elements: $x \succsim y$ means $x \in C(\{x, y\})$. It is complete because these choice sets are not empty. The weak axiom, applied to the menu $\{x, y, z\}$ and the menus with two elements inside it, gives transitivity; applied to a menu $S$ and the sets $\{x, y\}$ with $x, y \in S$, it shows that the relation rationalizes $C$. Condition 3 implies the weak axiom by comparing $S$ and $T$ with the menu $\{x, y\}$, which is contained in both. Conversely, if a weak order rationalizes $C$, the weak axiom follows from transitivity, and the weak axiom gives condition 3 directly. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Arrow's article for the equivalence of the weak axiom, independence of irrelevant alternatives and choice by an ordering, compare the statement and its family of menus with it and give the place.

## Depends on

- [Rational preference relation](preference.md)
- [Choice rule of a rational preference](choice-2.md)

## Proof depends on

None.

## Sources

- K. J. Arrow, "Rational choice functions and orderings", *Economica* 26 (1959), 121–127 (not read; unverified).
- A. K. Sen, "Choice functions and revealed preference", *Review of Economic Studies* 38 (1971), 307–317, [doi:10.2307/2296384](https://doi.org/10.2307/2296384) (not read; unverified).
