# A logarithmic bound on finite solution sets, and the form of infinite ones

Let $\Gamma$ be an alphabet of constants and $X$ a variable. A one-variable word equation is a pair $(U, V)$ of words over $\Gamma \cup \{X\}$, and a solution of it is a constant-preserving morphism $h$ with $h(U) = h(V)$; such a morphism is determined by the word $h(X)$, and is written $[h(X)]$, with $h(X)$ its solution word. The set of solutions of an equation $E$ is $\mathrm{Sol}(E)$, and $E$ is trivial if $U = V$.

1. If a variable occurs $n\ge1$ times in an equation with finitely many solutions, the solution count is at most $8\log n+c$ for an absolute constant $c$. Nowotka and Saarela do not specify the logarithm base.
2. An infinite solution set of a nontrivial equation consists precisely of substitutions $X\mapsto (pq)^i p$ for $i\ge0$, for some words $p,q$ with $pq$ primitive.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Theorem 6, which cites Laine and Plandowski, Theorems 23, 26 and 29.
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Theorem 2.9. This is the extended version of the conference paper above, and it carries the proofs.
- Markku Laine and Wojciech Plandowski, "Word equations with one unknown", *International Journal of Foundations of Computer Science* 22(2):345–375, 2011, <https://doi.org/10.1142/S0129054111008088>, Theorems 23, 26 and 29, as cited in the source.
