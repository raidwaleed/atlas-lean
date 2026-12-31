# Exhaustive enumeration of pairwise independent seeds over a finite field

Let $F$ be a finite field with $q$ elements, let $1 \le n \le q$, and let $c_1, \dots, c_n$ be distinct elements of $F$. Let $f : F^n \to \mathbb{R}$ be a sum of functions of at most two coordinates,

$$f(x_1, \dots, x_n) = \sum_{i = 1}^{n} g_i(x_i) + \sum_{1 \le i < j \le n} h_{ij}(x_i, x_j),$$

with arbitrary functions $g_i : F \to \mathbb{R}$ and $h_{ij} : F^2 \to \mathbb{R}$, and let $\mu$ be the mean of $f(x)$ over all $x \in F^n$. For a *seed* $(a, b) \in F^2$ put

$$X(a, b) = (a c_1 + b, \, a c_2 + b, \, \dots, \, a c_n + b) \in F^n .$$

Then the mean of $f(X(a, b))$ over the $q^2$ seeds is $\mu$. Hence computing $f(X(a, b))$ for each of the $q^2$ seeds and keeping a seed with the largest value gives, without random choices, a point $x \in F^n$ with $f(x) \ge \mu$.

If $n \ge 2$ and $q$ is the least power of $2$ that is at least $n$, there are fewer than $4n^2$ seeds, while $F^n$ has $q^n$ points.

## Expansion

For a uniformly random seed, each coordinate of $X(a, b)$ is uniform on $F$, and any two of them are together uniform on $F^2$. So each term $g_i$ and each term $h_{ij}$ has the same mean over the seeds as over $F^n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Luby's article for the removal of randomness by trying all points of a small pairwise independent sample space, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Pairwise independence with two field elements of randomness](../../TheoryOfComputation/pseudorandomness-and-one-way-functions/small-bias-hashing-and-pseudorandom-generators/scalar-field-hash/is-pairwise-independent-scalar.md)

## Sources

- M. Luby, "A simple parallel algorithm for the maximal independent set problem", *SIAM Journal on Computing* 15(4) (1986), 1036–1053 (not read; unverified).
- N. Alon, L. Babai and A. Itai, "A fast and simple randomized parallel algorithm for the maximal independent set problem", *Journal of Algorithms* 7(4) (1986), 567–583, [doi:10.1016/0196-6774(86)90019-2](https://doi.org/10.1016/0196-6774%2886%2990019-2) (not read; unverified).
