# Length series of an unambiguous regular expression

Let $r$ be an [unambiguous regular expression](unambiguous-regular-expression.md) over a finite alphabet, let $L$ be the language that $r$ denotes, and let $L(z)\in\mathbb Q[[z]]$ be the [length series](length-series-of-a-language.md) of $L$. Then there are polynomials $P,Q\in\mathbb Q[z]$ with $Q(0)=1$ and

$$L(z)\,Q(z)=P(z).$$

So $L(z)=P(z)/Q(z)$ is a rational series.

See [Length series of a disjoint union of languages](length-series-of-a-disjoint-union.md), [Length series of an unambiguous product of languages](length-series-of-an-unambiguous-product.md) and [Length series of the Kleene star of a uniquely decodable language](length-series-of-a-kleene-star.md).

## Proof sketch

(outline; not compared with the source's proof)

Apply the rules for [disjoint unions](length-series-of-a-disjoint-union.md), [unambiguous products](length-series-of-an-unambiguous-product.md) and [Kleene stars](length-series-of-a-kleene-star.md) throughout the unambiguous regular expression, except inside a product in which one factor denotes the empty language; such a product has the length series $0$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.3.1, (11)–(12), printed p. 301; Appendix A.7, regular expression multiplicity and unambiguity, printed pp. 733–735](https://ac.cs.princeton.edu/home/AC.pdf).
