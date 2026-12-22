# Connecting homomorphisms for the evaluation pairing

Let $G$ be profinite and $C$ a discrete $G$-module. For a discrete $G$-module $M$ write
$M^*=\operatorname{Hom}_{\mathbb Z}(M,C)$ with action $(sf)(m)=s f(s^{-1}m)$ for $s\in G$, $f\in M^*$,
$m\in M$. Consider a short exact sequence of discrete $G$-modules and its sequence of duals:

$$
\begin{aligned}
0&\longrightarrow K\xrightarrow{\,i\,} E\xrightarrow{\,r\,} Q\longrightarrow 0,\\
0&\longrightarrow Q^*\xrightarrow{\,r^*\,} E^*\xrightarrow{\,i^*\,} K^*\longrightarrow 0.
\end{aligned}
$$

Assume that $G$ is finite or that $K,E,Q$ are all finitely generated abelian groups. Give the duals the
discrete topology and assume that the second sequence, whose arrows are precomposition, is also exact.
Denote the respective connecting maps by $\delta$ and $\delta^*$. Use evaluation $(f,m)\mapsto f(m)$,
with the dual as the first factor of each product. For $p,q\ge 0$, $u\in H^p(G,K^*)$, $v\in H^q(G,Q)$,

$$
(\delta^* u)\cup v+(-1)^p u\cup(\delta v)=0\quad\text{in }H^{p+q+1}(G,C).
$$

## Expansion

Supply a source or formal proof for the identity with this order of evaluation and sign. The coefficient
construction alone does not give compatibility with the two connecting homomorphisms, and exactness of
the dual sequence is a hypothesis, not part of that construction.

## Depends on

- [Discrete Hom module for the evaluation pairing](hom-module.md)
- [Cup product through a pairing of modules](pairings.md)
- [The long exact cohomology sequence](../../discrete-coefficients/long-exact-cohomology-sequence.md)

## Proof depends on

- [Cup products for two exact sequences](two-exact-sequences.md)

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge (2006),
  <https://www.jmilne.org/math/Books/ADTnot.pdf>: Chapter I,
  §0, pp. 4–5, for the Hom action and finite generation condition, and Proposition 0.14(a), pp. 9–10, for
  pairings with Hom coefficients.
- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Examples 2.2.5(b), p. 65, and Theorem 2.2.13, p. 67, for discreteness when $G$ is finite and for the
  connecting maps. The signed evaluation identity is derived here.
