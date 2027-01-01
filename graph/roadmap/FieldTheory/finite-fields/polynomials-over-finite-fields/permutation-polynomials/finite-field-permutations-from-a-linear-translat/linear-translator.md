# Linear translator of a finite-field function

**Definition (Kyureghyan, §2, equation (2), pp. 2–3).** Let $q$ be a prime power, let $n\ge 1$, and let $K=\mathbb{F}_q$ be the subfield of $E=\mathbb{F}_{q^n}$ with $q$ elements. For a function $f:E\to K$ and a scalar $b\in K$, a nonzero element $\gamma\in E$ is a **linear translator with parameter $b$** for $f$ if

$$f(x+u\gamma)-f(x)=ub\qquad(x\in E,\ u\in K).$$

The same definition is used when $K$ is any field and $E$ is any field that is an algebra over $K$; then $u\gamma$ is the product of $\gamma$ with the image of $u$ in $E$.

See [The Galois field with pⁿ elements](../../../finite-field-existence.md) for the field $\mathbb F_{q^n}$, [Subfield](../../../../../Algebra/rings-and-fields/subfield.md) for subfields, and [When a linear translator gives a permutation](permutation-or-equal-fibers.md) and [Iterates of a finite-field map defined by a linear translator](iterate-formula.md) for the map $x\mapsto x+\gamma f(x)$.

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, equation (2), pp. 2–3. Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
