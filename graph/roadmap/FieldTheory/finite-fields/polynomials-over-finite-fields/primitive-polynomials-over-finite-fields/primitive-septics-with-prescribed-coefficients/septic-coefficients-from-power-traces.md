# Three power traces determine the leading coefficients of a septic minimal polynomial

Let $q=p^r$ with $p\ge 5$ prime and $r\ge 1$. Let $\alpha\in\mathbb F_{q^7}$ have monic minimal polynomial of degree seven over $\mathbb F_q$, with coefficients $A,B,C$ at $X^6,X^5,X^4$, respectively. For $j\in\{1,2,3\}$ put $s_j=\sum_{i=0}^{6}(\alpha^j)^{q^i}$, the trace of $\alpha^j$ to $\mathbb F_q$. Then

$$A=-s_1,\qquad B=\frac{s_1^2-s_2}{2},\qquad C=\frac{-s_1^3+3s_1s_2-2s_3}{6}.$$

The divisions are in $\mathbb F_q$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Minimal polynomial of an algebraic element](../../../../extensions-and-closure/algebraic-extensions-and-degree/minimal-polynomial.md), for the polynomial with the coefficients $A,B,C$, and [Summing the Frobenius iterates of a field element](../../../structure-of-finite-fields/trace-as-a-sum-of-frobenius-powers/summing-the-frobenius-iterates-of-a-field-elemen.md), for $s_j$ as the trace of $\alpha^j$ to $\mathbb F_q$

## Proof depends on

- [Septic coefficients as traces of conjugate products](septic-coefficient-conjugate-trace.md)

## Sources

- Donald Mills, *Existence of primitive polynomials with three coefficients prescribed*, *JP Journal of Algebra, Number Theory and Applications* 4 (2004), no. 1, 1–22; arXiv:math/0305383v1, §2, Theorem 2.3, pp. 4–5.
