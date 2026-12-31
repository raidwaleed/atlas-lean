# Multidimensional Szemerédi theorem of Furstenberg and Katznelson

Let $r \ge 1$ be an integer, let $F$ be a nonempty finite subset of $\mathbb Z^r$, and let $\delta > 0$ be a real number. Then there is an integer $N_0 \ge 1$ such that for every integer $N \ge N_0$, every set $A \subseteq \{0, 1, \dots, N-1\}^r$ with $|A| \ge \delta N^r$ contains a translate of a positive multiple of $F$: there are $a \in \mathbb Z^r$ and an integer $d > 0$ with

$$a + d f \in A \quad\text{for all } f \in F.$$

## Expansion

If $F$ has one element, it is enough that $A$ is not empty. Otherwise let $F = \{f_0, \dots, f_{k-1}\}$ with $k \ge 2$ elements, and let $m$ be a dimension for which the density Hales–Jewett theorem holds for the alphabet $\{0, \dots, k-1\}$ and the density $\delta/2$. The map $\varphi(w) = f_{w_1} + \cdots + f_{w_m}$ sends the points of a combinatorial line in $\{0, \dots, k-1\}^m$ with $d$ free coordinates to the points $c + d f_0, \dots, c + d f_{k-1}$, for some $c \in \mathbb Z^r$. For each word $w$ there are $|A| \ge \delta N^r$ vectors $t \in \mathbb Z^r$ with $t + \varphi(w) \in A$, and all of them lie in one cube with $(N + C)^r$ points, where $C$ does not depend on $N$. So, if $N$ is large, there is a $t$ for which $t + \varphi(w) \in A$ for at least $(\delta/2) k^m$ of the words $w$. These words contain a combinatorial line, and it gives the wanted points of $A$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Furstenberg and Katznelson for the multidimensional Szemerédi theorem, compare the statement for finite cubes with it and give the place.

## Depends on

None.

## Proof depends on

- [Density Hales–Jewett theorem](../../ramsey-theory/structural-ramsey/density-hales-jewett-theorem/density-hales-jewett.md)

## Sources

- H. Furstenberg and Y. Katznelson, "An ergodic Szemerédi theorem for commuting transformations", *Journal d'Analyse Mathématique* 34 (1978), 275–291 (not read; unverified).
