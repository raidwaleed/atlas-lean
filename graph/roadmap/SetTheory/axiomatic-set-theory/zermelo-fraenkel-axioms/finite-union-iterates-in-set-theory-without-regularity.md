# Finite union iterates in set theory without regularity

Let $T$ be [ZF](zf-axioms.md) with Foundation, also called Regularity, omitted.
Write $0=\varnothing$ and $S(n)=n\cup\{n\}$. An inductive set contains $0$ and is closed under $S$.
Write $\omega$ for the least inductive set under inclusion.

Let $F(A,n,Y)$ be the single formula of the membership language saying that $n\in\omega$
and there is a function $f$ with domain $S(n)$ such that

$$
f(0)=A,\qquad f(n)=Y,\qquad
\forall k\in n\quad f(S(k))=\bigcup f(k).
$$

Here a function is a set of [ordered pairs](../ordered-pair.md) with exactly one value for
each argument in its domain and no other arguments. All set operations and function values
abbreviate formulas using only membership and equality.

The theory $T$ proves that $\omega$ exists and that for every set $A$ and every $n\in\omega$
there is exactly one $Y$ with $F(A,n,Y)$. Writing $U_n(A)$ for this $Y$, the theory proves

$$
U_0(A)=A,\qquad U_{S(n)}(A)=\bigcup U_n(A)
$$

for all such $A,n$, and proves that the range $R_A=\{Y:\exists n\in\omega\ F(A,n,Y)\}$
is a set. The quantifier over $n$ is internal to $T$, not a separate assertion for each numeral.

## Depends on

- [Zermelo–Fraenkel set theory](zf-axioms.md) with Foundation omitted, including its Replacement schema.
- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md)
- [Successor formula](../zermelo/successor-formula.md)
- [Ordered pair of sets](../ordered-pair.md)

## Proof depends on

- [Infinity](../zermelo/infinity-sentence.md)
- [Separation](../zermelo/separation-sentence.md)
- [Pairing](../zermelo/pairing-sentence.md)
- [Union](../zermelo/union-sentence.md)
- [Extensionality](../zermelo/extensionality-sentence.md)

## Expansion

Separate induction on the least inductive set from existence and uniqueness of the finite
function graphs and collection of their last values by Replacement.

## Sources

The lemma is derived here. The [axiom list](zf-axioms.md) supplies the conventions.
