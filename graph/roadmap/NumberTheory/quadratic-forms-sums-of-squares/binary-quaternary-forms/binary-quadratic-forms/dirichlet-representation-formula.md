# Dirichlet's formula for the representations of an integer by the forms of a discriminant

Let $D$ be an integer that is not a square and satisfies $D \equiv 0$ or $1 \pmod 4$. Let $\mathcal{F}$ be a set of forms $f(x, y) = a x^2 + b x y + c y^2$ with integers $a, b, c$ and $b^2 - 4ac = D$ that contains exactly one form from each proper equivalence class of such forms. For $f \in \mathcal{F}$ let $\operatorname{Aut}^+(f)$ be the group of the matrices $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with $f(\gamma v) = f(v)$ for all $v \in \mathbb{Z}^2$. Let $n \ge 1$ be an integer that is prime to $D$. The group $\operatorname{Aut}^+(f)$ acts on the set of the $v \in \mathbb{Z}^2$ with $f(v) = n$; let $R_f(n)$ be the number of its orbits. Then

$$
\sum_{f \in \mathcal{F}} R_f(n) = \sum_{d \mid n} \Bigl( \frac{D}{d} \Bigr) ,
$$

where $d$ runs over the positive divisors of $n$ and $\bigl( \frac{D}{\cdot} \bigr)$ is the Kronecker symbol. In particular each $R_f(n)$ is finite, and only finitely many of them are not $0$.

## Expansion

A vector $v$ with $f(v) = n$ is $e$ times a vector with coprime coordinates, where $e \ge 1$ and $e^2$ divides $n$. So it is enough to count the orbits of the $v$ with coprime coordinates and $f(v) = m$, for $m = n/e^2$. Such a $v$ is the first column of a matrix in $\mathrm{SL}_2(\mathbb{Z})$, which takes $f$ to a form with first coefficient $m$, and the middle coefficient of this form is determined by $v$ modulo $2m$. This gives a bijection between the orbits, for all $f \in \mathcal{F}$ together, and the classes $b$ modulo $2m$ with $b^2 \equiv D \pmod{4m}$. For $m$ prime to $D$ the number of these classes is the product of $1 + \bigl( \frac{D}{p} \bigr)$ over the primes $p$ that divide $m$. The sum over all $e$ is a multiplicative function of $n$, and a comparison at prime powers gives the formula. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Zagier's book for the total number of representations of an integer by the forms of a given discriminant, compare the statement and the conditions on $n$ with it and give the place.

## Depends on

- [Proper equivalence of binary quadratic forms](properly-equivalent.md)
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md)

## Proof depends on

- [A primitively represented integer is the first coefficient of a properly equivalent form](../composition-of-binary-quadratic-forms/exists-properly-equivalent-fst-eq.md)

## Related topics

- [Automorphs of a primitive binary quadratic form and Pell's equation](automorphs-and-pell-equation.md)
- [Primitive representations by the reduced forms and square roots of the discriminant](../class-number-bounds/goldfeld-oesterle-class-number-criterion-proof/sum-nat-card-primitive-representations.md)

## Sources

- D. Zagier, *Zetafunktionen und quadratische Körper*, Springer, 1981 (not read; unverified).
- P. G. L. Dirichlet and R. Dedekind, *Vorlesungen über Zahlentheorie*, Vieweg, 1863 (not read; unverified).
