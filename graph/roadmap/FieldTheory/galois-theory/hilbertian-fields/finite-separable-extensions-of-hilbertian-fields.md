# Hilbertian fields and finite separable extensions

A field $K$ is called Hilbertian here if for every finite set of polynomials $f(T, X) \in K[T][X]$ that are irreducible in $K(T)[X]$ and separable in $X$, and for every finite set $S \subseteq K$, there is $a \in K \setminus S$ such that each $f(a, X)$ is irreducible in $K[X]$ and has the same degree in $X$ as $f$.

Let $K$ be a Hilbertian field and let $L$ be a finite separable extension of $K$. Then $L$ is Hilbertian. Moreover, for every finite set of polynomials over $L$ and every finite set $S \subseteq L$ as in the definition for $L$, the element $a$ can be chosen in $K$.

## Expansion

One may assume that the polynomial $f$ over $L$ is monic in $X$. Let $F$ be the field $L(T)[X]/(f)$. It is a finite separable extension of $K(T)$, so $F = K(T)(y)$ for an element $y$ that is integral over $K[T]$. Let $p(T, Y)$ be the minimal polynomial of $y$. The rings $L[T][X]/(f)$ and $K[T][Y]/(p)$ become equal inside $F$ after the inversion of a suitable nonzero $h \in K[T]$. For $a \in K$ with $h(a) \ne 0$, reduction modulo $T - a$ therefore gives an isomorphism of $L[X]/(f(a, X))$ with $K[Y]/(p(a, Y))$. If $p(a, Y)$ is irreducible over $K$, both are fields, and $f(a, X)$ is irreducible over $L$. For several polynomials $f$, choose $a$ for all the polynomials $p$ at once. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Fried and Jarden for the theorem on finite separable extensions of Hilbertian fields, compare the statement and the definition of a Hilbertian field with it and give the place.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Separable extension](../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on

- [Primitive element theorem for finite separable field extensions](../../extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md)

## Related topics

- [Two criteria for Hilbertian fields: roots and irreducible specialisations](criteria-for-hilbertian-fields.md)

## Sources

- M. D. Fried and M. Jarden, *Field Arithmetic*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 11, Springer, 1986 (not read; unverified).
