# Unambiguous regular expression

Let $\alpha$ be an alphabet, finite or infinite. The regular expressions over $\alpha$ are built from $\varnothing$, $\varepsilon$ and the letters $a\in\alpha$ by the sum $p+q$, the product $pq$ and the star $p^*$. Write $L(r)$ for the language that $r$ denotes. That $r$ is unambiguous is defined by recursion on $r$:

- $\varnothing$, $\varepsilon$ and every letter $a$ are unambiguous.
- $p+q$ is unambiguous when $p$ and $q$ are unambiguous and $L(p)\cap L(q)=\varnothing$.
- $pq$ is unambiguous when $L(p)=\varnothing$, or $L(q)=\varnothing$, or $p$ and $q$ are unambiguous and $uv=u'v'$ with $u,u'\in L(p)$ and $v,v'\in L(q)$ implies $u=u'$ and $v=v'$.
- $p^*$ is unambiguous when $p$ is unambiguous and $u_1\cdots u_k=v_1\cdots v_m$ with $k,m\ge0$ and all $u_i,v_j\in L(p)$ implies $k=m$ and $u_i=v_i$ for every $i$. The empty product, for $k=0$ or $m=0$, is the empty word.

See [Language denoted by a regular expression](../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md) and [Length series of an unambiguous regular expression](length-series-of-unambiguous-language-operations.md).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [Appendix A.7, regular expression multiplicity and unambiguity, printed pp. 733–735](https://ac.cs.princeton.edu/home/AC.pdf).
