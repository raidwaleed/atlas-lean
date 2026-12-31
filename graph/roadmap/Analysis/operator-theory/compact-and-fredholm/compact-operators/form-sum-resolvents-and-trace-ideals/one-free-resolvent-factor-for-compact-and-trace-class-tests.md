# One free resolvent factor for compact and trace-class tests

Let $A\ge\gamma I$ and $B$ be self-adjoint on a separable complex Hilbert space. Set $D=|B|^{1/2}$, $J=\operatorname{sgn}(B)$ (zero on the kernel), $Q=D((A-\gamma I)^{1/2})$ and suppose $Q\subseteq D(D)$. Suppose, for some $0\le a<1$ and $b\ge0$,

$$|\langle Du,JDu\rangle|\le a\|(A-\gamma I)^{1/2}u\|^2+b\|u\|^2,\qquad u\in Q.$$

Let $q_B(v,u)=\langle Dv,JDu\rangle$ on $D(D)$, with the inner product linear in $u$, let $q_A$ be the form of $A$ on $Q$, and let $S$ be the self-adjoint operator of the form sum $q_A+q_B$ on $Q$. At a common resolvent point $z$, write $R_T(z)=(T-zI)^{-1}$. If $DR_A(z)$ is compact, $R_S(z)-R_A(z)$ is compact. If $DR_A(z)$ is Hilbert–Schmidt, $R_S(z)-R_A(z)$ is trace class. Here Hilbert–Schmidt means that the sum of the squared output norms on an orthonormal basis is finite. The tested factor uses the **full** resolvent, not its square root.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Lower bound for a symmetric Hilbert-space operator](../../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Polar decomposition of a closed densely defined operator](../../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Operator representing a closed semibounded form](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/operator-representing-a-closed-semibounded-form.md)
- [Representation of a densely defined closed nonnegative form](../../../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): after adding a scalar multiple of the inner product to make the form nonnegative.
- [Trace-class operators on an arbitrary Hilbert space](../../../spectral-theory/trace-class-and-traces/trace-class-operators.md)
- [Relative form compactness at a real shift](../../resolvent-differences-for-line-potentials/relative-form-compactness.md): compactness of a bounded operator means that its unit ball image has compact closure, not that the perturbing form is relatively compact.
- [A separable Hilbert space admits a countable Hilbert basis](../../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md)

## Proof depends on

- [Spectral form domain as a shifted completion](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/spectral-form-domain-as-a-completion.md): with lower bound $\gamma$, the shifted form norm makes $Q$ complete. It contains the dense domain of $A$.
- [KLMN closure of a relatively bounded form sum](../../resolvent-differences-for-line-potentials/klmn-closed-form-sum.md): the nonnegative part $q_A[u]-\gamma\|u\|^2$ equals $\|(A-\gamma I)^{1/2}u\|^2$. The sum on $Q$ is closed with lower bound $\gamma-b$.
- [Two ordered resolvent identities for a form sum](two-ordered-resolvent-identities-for-a-form-sum.md): the first identity at $z$ has the compact candidate $DR_A(z)$ on the right. For the trace-class test use the second identity at a real point $w$.
- [Compact operators as a closed star ideal](../../calkin/compact-endomorphism-closed-star-ideal.md): the other factors in the first identity are bounded, so a compact $DR_A(z)$ gives a compact difference.
- [Half-resolvent test for relative form boundedness](../../../symmetric-and-closed-unbounded-operators/half-resolvent-test-for-relative-form-boundedness.md): items 2 and 3: choose real $\lambda>b-\gamma$, set $w=-\lambda$ and $P=(A+\lambda I)^{-1/2}$. The inclusion $Q\subseteq D(D)$ makes $F=DP$ everywhere defined and bounded.
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): $C=F^*JF$ represents $q_B(Px,Py)=\langle Fx,JFy\rangle$ in the sense that this expression equals $\langle x,Cy\rangle$.
- [Inverting a form sum below its lower bound](inverting-a-form-sum-below-its-lower-bound.md): take $v=q_B|_{Q\times Q}$. Then $R_S(w)=PGP$ with $G=(I+C)^{-1}$ bounded and $R_A(w)=P^2$.
- [Closedness of the adjoint, and the closure as the double adjoint](../../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): item 1 gives closedness of the self-adjoint operators for the resolvent identities.
- [First resolvent identity with a left operator factor](../relative-bounds-and-compact-resolvent-products/first-resolvent-identity-with-a-left-operator-factor.md): $D(A)\subseteq Q\subseteq D(D)$, so $K=DR_A(w)=DR_A(z)[I+(w-z)R_A(w)]$.
- [Polar decomposition of a closed densely defined operator](../../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): write $K=U|K|$. Since $|K|$ annihilates $\ker K$ and is self-adjoint, its range lies in $(\ker K)^\perp$. Thus $U^*K=|K|$ by the initial-space isometry.
- [Adjoint of a composition of bounded operators](../../../bounded-operators/adjoints-projections-and-block-operators/adjoint-comp.md): $K^*=|K|U^*=U^*KU^*$.
- [Bounded composition preserves the Hilbert–Schmidt class](../../resolvent-differences-for-line-potentials/hilbert-schmidt-bounded-composition.md): right multiplication gives the Hilbert–Schmidt property of $K$ from the original test. Bounded composition then gives it for $K^*$ and for $JDR_S(w)$ by the calculation below.
- [A product of two Hilbert–Schmidt operators is trace class](../../resolvent-differences-for-line-potentials/hilbert-schmidt-product-is-trace-class.md): apply to $K^*$ and $JDR_S(w)$; the second ordered identity gives the negative of this product.
- [Bounded-factor identity for changing the resolvent point](../../resolvent-differences-for-line-potentials/resolvent-difference-change-of-point.md): for $\Delta=R_S-R_A$, $\Delta(z)=[I+(z-w)R_A(z)]\Delta(w)[I+(z-w)R_S(z)]$.
- [The trace-class ideal and its cyclic trace](../../../spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md): the sign and both outside factors preserve trace class.

## Expansion

The key is to recover a second Hilbert–Schmidt factor without testing $DP$ for that property. Since $G=I-GC$, the perturbed product satisfies

$$DR_S(w)=FGP=FP-FGF^*JFP=(I-FGF^*J)K,\qquad K=FP.$$

Here $P$ maps into $Q$, so $D$ acts only through the bounded composition $F$. Thus $JDR_S(w)$ is a bounded left multiple of the same full-resolvent factor $K$ that occurs, adjointed, on the other side. No smallness of $\|F\|$ is needed: it is the signed form representative $F^*JF$ whose norm is below one.

Source check: compare this factorization with the real shift and sign in the proof of Lemma 6.29.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=190), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.5, relative form bound (6.41), p. 174, Theorem 6.24, p. 175, and Lemma 6.29 and proof, p. 178; Corollary 6.13 and Lemma 6.14, p. 167; change of point in the proof of Lemma 6.21, p. 172.
