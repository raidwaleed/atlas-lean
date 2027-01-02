# Ramsey numbers for sets of fixed size and finitely many colours

Let $r \ge 1$ and $c \ge 1$ be integers, and let $k_1, \dots, k_c$ be integers with $k_i \ge r$ for every $i$. Then there is a natural number $n$ with the following property: for every set $X$ with $n$ elements and every colouring of the $r$-element subsets of $X$ with the colours $1, \dots, c$ there are a colour $i$ and a subset $Y \subseteq X$ with $k_i$ elements such that every $r$-element subset of $Y$ has the colour $i$.

Let $R_r(k_1, \dots, k_c)$ be the least such $n$. If $r \ge 2$ and $k_i > r$ for every $i$, then

$$R_r(k_1, \dots, k_c) \le 1 + R_{r-1}(N_1, \dots, N_c), \qquad N_i = R_r(k_1, \dots, k_{i-1}, k_i - 1, k_{i+1}, \dots, k_c).$$

## Expansion

For $r = 1$ the pigeonhole principle gives the number $1 + \sum_i (k_i - 1)$. For $r \ge 2$ use induction on $r$ and, for fixed $r$, on $k_1 + \dots + k_c$. If $k_i = r$ for some $i$ and $c \ge 2$, then either some $r$-element set has the colour $i$, and one can take it for $Y$, or the colour $i$ does not occur and can be left out; if $c = 1$, the number $k_1$ has the property. Now let all $k_i$ be larger than $r$, and let $X$ have $1 + R_{r-1}(N_1, \dots, N_c)$ elements. Fix $x \in X$, and give to each $(r-1)$-element subset $A$ of $X \setminus \{x\}$ the colour of $A \cup \{x\}$. There are a colour $i$ and a set $Z \subseteq X \setminus \{x\}$ with $N_i$ elements all of whose $(r-1)$-element subsets have the colour $i$. By the choice of $N_i$ the set $Z$ contains a set $Y$ as wanted for some colour $j \ne i$, or a set $Y'$ with $k_i - 1$ elements all of whose $r$-element subsets have the colour $i$. In the second case $Y' \cup \{x\}$ is a set as wanted for the colour $i$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Erdős and Szekeres for the recursive bound on Ramsey numbers for sets of a fixed size, compare it and the case of more than two colours with the statement and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Finite Ramsey theorem for pairs](ramsey-two-uniform.md)
- [Infinite Ramsey theorem](infinite-ramsey-theorem.md)
- [Strengthened finite Ramsey theorem (Paris–Harrington principle)](paris-harrington.md)

## Sources

- F. P. Ramsey, "On a problem of formal logic", *Proceedings of the London Mathematical Society* (2) 30 (1930), 264–286 (not read; unverified).
- P. Erdős and G. Szekeres, "A combinatorial problem in geometry", *Compositio Mathematica* 2 (1935), 463–470 (not read; unverified).
