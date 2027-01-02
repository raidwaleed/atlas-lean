# Inverse of a permutation defined by a linear translator

Let $K=\mathbb F_q\subseteq E=\mathbb F_{q^n}$, where $q$ is a prime power and $n\ge1$. Suppose $f:E\to K$, $\gamma\in E\setminus\{0\}$ and $b\in K$ satisfy $f(x+u\gamma)-f(x)=ub$ for every $x\in E$ and every $u\in K$. If $b\ne-1$, the inverse of $T(x)=x+\gamma f(x)$ is the following map on $E$:

$$T^{-1}(y)=y-\frac{\gamma}{1+b}\,f(y).$$

## Proof sketch

The [iterate formula](iterate-formula.md) gives the displacement coefficient in every positive iterate (Kyureghyan, §2, Lemma 4, p. 6). For Theorem 4 (p. 7), use the bijectivity criterion and identify the iterate immediately before a return to the identity: the return at the characteristic of $E$ when $b=0$, or at the multiplicative order of $1+b$ in $K^\times$ when $b\ne0$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Subfield](../../../../../Algebra/rings-and-fields/subfield.md)
- [Linear translator of a finite-field function](linear-translator.md)
- [Bijective function](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [A function on a nonempty set has a left inverse if and only if it is injective](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/one-sided-inverses.md)

## Proof depends on

None. The translator law gives $f(T(x))=(1+b)f(x)$, and both compositions of $T$ with the displayed map are then the identity.

## Related results

- [When a linear translator gives a permutation](permutation-or-equal-fibers.md), which also treats the case $b=-1$
- [Iterates of a finite-field map defined by a linear translator](iterate-formula.md): Kyureghyan's Theorem 4 obtains the inverse from the iterate before a return to the identity
- [Fixed points and cycle lengths of a translator permutation](lengths-of-the-cycles.md)
- [Permutation polynomial over a finite field](../is-permutation-polynomial.md)

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, equation (2) (pp. 2–3), Lemma 4 (p. 6) and Theorem 4 (p. 7). Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
