# The degree comparison in the induction for the grid bound

**Lemma.** Let $n\ge 2$ and let $a_i,b_i$ be integers with $1\le b_i\le a_i$ for $1\le i\le n$. Write $m$ and $m'$ for the [product minima](prefilled-product-minimum.md) $m(a_1,\ldots,a_n;b_1,\ldots,b_n;\,\cdot\,)$ and $m(a_1,\ldots,a_{n-1};b_1,\ldots,b_{n-1};\,\cdot\,)$. Let $d$, $e$ and $d'$ be integers with

$$
0\le e\le a_n-b_n,\qquad e\le d\le\sum_{i=1}^n(a_i-b_i),\qquad 0\le d'\le d-e.
$$

Then

$$
m\Bigl(\sum_{i=1}^n a_i-d\Bigr)\le (a_n-e)\,m'\Bigl(\sum_{i=1}^{n-1}a_i-d'\Bigr).
$$

In the induction for the lower bound on nonzero evaluations on a finite grid, $e$ is the degree of the polynomial in the last variable, $d'$ the total degree of its leading coefficient in that variable, and $a_n-e$ the number of nonzero values guaranteed on each fiber where that coefficient does not vanish.

## Depends on

- [The product minimum with lower and upper bounds](prefilled-product-minimum.md)

## Proof depends on

- [The product minimum grows with the prescribed sum](product-minimum-grows-with-the-sum.md)
- [Fixing the last entry bounds the product minimum](fixing-the-last-entry.md)

## Sources

- The lemma is derived here. It is the comparison used in the induction step of Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, *On Zeros of a Polynomial in a Finite Grid*, *Combinatorics, Probability and Computing* 27 (2018), 310–333, [arXiv:1508.06020v2](https://arxiv.org/abs/1508.06020v2), §3.2, p. 8 (not read; unverified).
