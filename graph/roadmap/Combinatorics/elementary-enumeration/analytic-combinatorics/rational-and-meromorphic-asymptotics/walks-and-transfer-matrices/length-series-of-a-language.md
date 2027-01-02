# Length series of a language over a finite alphabet

Let $\alpha$ be a finite alphabet and let $L$ be a language over $\alpha$, that is, a set of finite words. For $n\ge0$ let $c_n(L)$ be the number of distinct words of length $n$ in $L$, a natural number. The length series of $L$ is the formal power series

$$L(z)=\sum_{n\ge0}c_n(L)\,z^n\in\mathbb Q[[z]].$$

See [Count At Length](../../../../../TheoryOfComputation/undecidable-problems/extended-finite-automata/count-at-length.md), [Length series of a disjoint union of languages](length-series-of-a-disjoint-union.md), [Length series of an unambiguous product of languages](length-series-of-an-unambiguous-product.md), [Length series of the Kleene star of a uniquely decodable language](length-series-of-a-kleene-star.md) and [Length series of an unambiguous regular expression](length-series-of-unambiguous-language-operations.md).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.3.1, (11)–(12), printed p. 301; Appendix A.7, regular expression multiplicity and unambiguity, printed pp. 733–735](https://ac.cs.princeton.edu/home/AC.pdf).
