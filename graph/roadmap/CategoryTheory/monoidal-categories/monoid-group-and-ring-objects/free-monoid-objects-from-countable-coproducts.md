# Free monoid objects from countable coproducts of tensor powers

Let $C$ be a [monoidal category](../monoidal-structures-on-categories/statement.md) with tensor product $\otimes$ and unit object $I$. Suppose that $C$ has all finite and countably infinite coproducts, the empty one included, and that for every object $Y$ of $C$ the functors $Y \otimes -$ and $- \otimes Y$ preserve them.

Let $X$ be an object of $C$. Put $X^{\otimes 0} = I$ and $X^{\otimes (n+1)} = X^{\otimes n} \otimes X$ for $n \ge 0$, and let

$$T(X) = \coprod_{n \ge 0} X^{\otimes n}, \qquad \iota_n \colon X^{\otimes n} \to T(X),$$

be the coproduct with its coprojections. For $p, q \ge 0$ let $a_{p,q} \colon X^{\otimes p} \otimes X^{\otimes q} \to X^{\otimes (p+q)}$ be the canonical isomorphism, which is a composite of associators and unitors and their inverses, tensored with identities.

1. There is exactly one arrow $\mu \colon T(X) \otimes T(X) \to T(X)$ with $\mu \circ (\iota_p \otimes \iota_q) = \iota_{p+q} \circ a_{p,q}$ for all $p, q \ge 0$. With the multiplication $\mu$ and the unit $\iota_0 \colon I \to T(X)$, the object $T(X)$ is a [monoid object](internal-monoid-structures/statement.md) of $C$.
2. Let $\eta \colon X \to T(X)$ be the composite of the unitor $X \cong I \otimes X = X^{\otimes 1}$ and $\iota_1$. For every monoid object $A$ of $C$ and every arrow $f \colon X \to A$ of $C$ there is exactly one morphism of monoid objects $h \colon T(X) \to A$ with $h \circ \eta = f$.

## Expansion

Since the tensor product preserves the coproducts in each variable, $T(X) \otimes T(X)$ is the coproduct of the objects $X^{\otimes p} \otimes X^{\otimes q}$, with the coprojections $\iota_p \otimes \iota_q$. This gives $\mu$. The unit and associativity laws can be tested on the summands, and there they hold by the coherence theorem for monoidal categories. For an arrow $f \colon X \to A$ into a monoid object with multiplication $\mu_A$, let $f_0 \colon I \to A$ be the unit of $A$ and let $f_{n+1} = \mu_A \circ (f_n \otimes f)$. The arrow $h$ with $h \circ \iota_n = f_n$ for all $n \ge 0$ is a morphism of monoid objects, by the unit and associativity laws in $A$. It is the only one with $h \circ \eta = f$, because $\iota_{n+1}$ is the product in $T(X)$ of $\iota_n$ and $\eta$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Mac Lane's book for the construction of free monoids in a monoidal category with countable coproducts, compare the statement with it and give the place.

## Depends on

- [Monoidal structures on categories](../monoidal-structures-on-categories/statement.md)
- [Internal monoid structures](internal-monoid-structures/statement.md)

## Proof depends on

- [Coherence in the free bicategory: statement](../../higher-categories/free-bicategories-strictification-and-coherence/coherence-in-the-free-bicategory/statement.md), for a quiver with one object

## Sources

- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics 5, Springer, 1998 (not read; unverified).
