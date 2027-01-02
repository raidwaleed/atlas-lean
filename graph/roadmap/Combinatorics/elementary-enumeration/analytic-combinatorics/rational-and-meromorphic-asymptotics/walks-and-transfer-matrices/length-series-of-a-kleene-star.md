# Length series of the Kleene star of a uniquely decodable language

Let $L$ be a language over a finite alphabet, and let $L^*$ be the set of the words $u_1\cdots u_k$ with $k\ge0$ and $u_1,\ldots,u_k\in L$; for $k=0$ this is the empty word. For a language $K$ write $K(z)\in\mathbb Q[[z]]$ for its [length series](length-series-of-a-language.md). Suppose that every word of $L^*$ has only one ordered factorisation into words of $L$, with zero factors allowed: if $k,m\ge0$, all $u_i$ and $v_j$ lie in $L$ and $u_1\cdots u_k=v_1\cdots v_m$, then $k=m$ and $u_i=v_i$ for every $i$. Then

$$L^*(z)=(1-L(z))^{-1},$$

the inverse being taken in $\mathbb Q[[z]]$. In particular $L$ does not contain the empty word, so $1-L(z)$ has constant coefficient $1$.

Under this hypothesis $L$ is called uniquely decodable.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.3.1, (11)–(12), printed p. 301; Appendix A.7, regular expression multiplicity and unambiguity, printed pp. 733–735](https://ac.cs.princeton.edu/home/AC.pdf).
