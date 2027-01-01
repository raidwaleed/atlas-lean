# Pure states and squared norms of orthogonal projections

Let $\iota$ be a finite index set and $u\in\mathbb C^\iota$ a unit column vector, so that $\sum_{i\in\iota}|u_i|^2=1$. Write $B^*$ for the conjugate transpose of a matrix $B$ and $\rho=uu^*$ for the corresponding [pure state](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md).

Let $E$ be an orthogonal projection on $\mathbb C^\iota$, meaning that $E^*=E$ and $E^2=E$. The [probability of the outcome](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md) with effect $E$ in a projective measurement of $\rho$ is

$$
\operatorname{Tr}(E\rho)=u^*Eu=\lVert Eu\rVert_2^2.
$$

Here $\lVert v\rVert_2^2=\sum_{i\in\iota}|v_i|^2$. In particular, this formula applies to each outcome $a$ of a finite projective measurement with effects $(E_a)_{a\in A}$ by taking $E=E_a$.

## Proof sketch

By [the formula for the entries of $Eu$](../../../../LinearAlgebra/matrix-algebra/the-matrix-action-on-module-valued-columns/a-row-computes-one-coordinate-of-the-action.md), the diagonal entry of $E\rho=(Eu)u^*$ at $i$ is $(Eu)_i\overline{u_i}$. The [trace](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md) is the sum of these entries, which is $u^*Eu$. Since $E=E^2$ and $E^*=E$, the matrix $E$ can be [moved across the inner product](../../../../Analysis/operator-theory/symmetric-operators-on-inner-product-spaces/moving-an-operator-across-the-inner-product.md):

$$
u^*Eu=u^*E(Eu)=(Eu)^*(Eu)=\lVert Eu\rVert_2^2 .
$$

## Sources

- The projection identity is derived here. For the measurement convention: J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Section 2.3 (measurements), <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf> (not read; unverified).
