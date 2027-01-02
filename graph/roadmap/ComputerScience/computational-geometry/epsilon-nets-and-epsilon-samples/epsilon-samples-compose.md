# Composition of ε-samples

Let $(X, \mathcal R)$ be a [range space](epsilon-net.md) and let $x \subseteq X$ be a finite nonempty set. For a finite nonempty multiset $Z$ of points and a range $r$, let $m_Z(r)$ be the fraction of the points of $Z$, counted with multiplicity, that lie in $r$; a finite set is a multiset without repetitions. For a real number $\varepsilon$ with $0 \le \varepsilon \le 1$, an *$\varepsilon$-sample* for $x$ is a finite nonempty multiset $C$ of points of $x$ such that $|m_x(r) - m_C(r)| \le \varepsilon$ for every range $r \in \mathcal R$.

Let $C \subseteq x$ be an $\varepsilon$-sample for $x$ without repeated points, let $C'$ be an $\varepsilon'$-sample for $C$ of the projected range space $(C, \{r \cap C : r \in \mathcal R\})$, and suppose that $\varepsilon + \varepsilon' \le 1$. Then $C'$, which may have repeated points, is an $(\varepsilon + \varepsilon')$-sample for $x$ of $(X, \mathcal R)$.

For a finite range space with $X$ nonempty and $x = X$, these are the $\varepsilon$-samples of the range space itself.

## Proof sketch

(outline; not compared with the source's proof)

For every range $r$ the triangle inequality gives $|m_x(r) - m_{C'}(r)| \le |m_x(r) - m_C(r)| + |m_C(r) - m_{C'}(r)|$. The first term is at most $\varepsilon$. The second is at most $\varepsilon'$, since $m_C(r) = m_C(r \cap C)$ and $m_{C'}(r) = m_{C'}(r \cap C)$.

## Sources

- S. Har-Peled, *Geometric Approximation Algorithms*, revised online chapter "On complexity, sampling, ε-nets and ε-samples" (Chapter 7), <https://sarielhp.org/book/chapters/vc_dim.pdf>: Claim 7.3.9 and its proof
