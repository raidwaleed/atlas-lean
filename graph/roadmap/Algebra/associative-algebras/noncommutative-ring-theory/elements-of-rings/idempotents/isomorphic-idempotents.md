# Isomorphic idempotents and the one-sided ideals that they generate

Let $R$ be an associative [ring with identity](../../../../rings-and-fields/ring-with-identity.md), not necessarily commutative, and let $e, f \in R$ be [idempotents](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md), which need not be different or orthogonal. Then the following are equivalent:

1. the left $R$-modules $Re$ and $Rf$ are isomorphic;
2. the right $R$-modules $eR$ and $fR$ are isomorphic;
3. there are elements $a \in eRf$ and $b \in fRe$ with $ab = e$ and $ba = f$;
4. there are elements $a, b \in R$ with $ab = e$ and $ba = f$.

Here $Re = \{re : r \in R\}$, $eR = \{er : r \in R\}$ and $eRf = \{erf : r \in R\}$. Idempotents $e$ and $f$ with these properties are called isomorphic.

## Expansion

Let $\varphi \colon Re \to Rf$ be an isomorphism of left modules, and put $a = \varphi(e)$ and $b = \varphi^{-1}(f)$. Since $\varphi(e) = \varphi(e \cdot e) = e \varphi(e)$, the element $a$ lies in $eRf$, and likewise $b$ lies in $fRe$. Moreover $e = \varphi^{-1}(a) = \varphi^{-1}(af) = a \varphi^{-1}(f) = ab$, and in the same way $f = \varphi(b) = \varphi(be) = b \varphi(e) = ba$. So condition 1 implies condition 3, which implies condition 4. If $a$ and $b$ are as in condition 4, then the elements $a' = eaf$ and $b' = fbe$ satisfy $a'b' = (ab)^5 = e$ and $b'a' = (ba)^5 = f$, so condition 3 holds. If $a$ and $b$ are as in condition 3, then $x \mapsto xa$ is an isomorphism of left modules from $Re$ to $Rf$ with the inverse $y \mapsto yb$, and $x \mapsto bx$ is an isomorphism of right modules from $eR$ to $fR$ with the inverse $y \mapsto ay$. Condition 2 implies condition 3 by the first argument in the ring with the multiplication in the reversed order, where $a$ and $b$ exchange their roles. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lam's book for isomorphic idempotents, compare the statement with it and give the place.

## Depends on

- [Ring with identity](../../../../rings-and-fields/ring-with-identity.md)
- [Idempotent element for a multiplication](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Module over a semiring](../../../../modules/module.md)
- [Linear map](../../../../modules/linear-map.md), for isomorphisms of modules

## Proof depends on

None.

## Sources

- T. Y. Lam, *A First Course in Noncommutative Rings*, second edition, Graduate Texts in Mathematics 131, Springer, 2001 (not read; unverified).
