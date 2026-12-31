# The first Dirichlet level of multiplicity three on the square

For the Dirichlet Laplacian $-\Delta$ on $(0,\pi)^2$, the first eigenvalue of multiplicity greater than two is $50$. Its eigenspace has dimension three. With $u_{pq}(x,y)=\sin(px)\sin(qy)$, a basis is $u_{17},u_{71},u_{55}$, where the subscripts here denote the ordered pairs $(1,7),(7,1),(5,5)$.

Here the multiplicity of a number is the number of times it occurs in the [Dirichlet spectrum](../../p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md) of the open square. The eigenspace is the real vector space of the real functions that are continuous on the closed square, zero on its four sides, twice continuously differentiable on the open square and satisfy $-\Delta u=50u$ there.

## Remarks

Interchanging the coordinates exchanges the first two modes. The third is not another ordering of that pair: $1^2+7^2=5^2+5^2$. This is not part of the formal statement.

## Proof sketch

Rescale the one-dimensional sine modes from $(0,1)$ to $(0,\pi)$. The product of modes with positive integer indices $p,q$ vanishes on the boundary and has eigenvalue $p^2+q^2$.

The rescaled one-dimensional sine system is complete and orthogonal; applying it successively in the two variables gives a complete orthogonal family of products. Thus eigenvalue multiplicity counts ordered positive index pairs, not unordered decompositions.

For completeness of the products, take a square-integrable function orthogonal to all of them. For each fixed first index its partial sine coefficient is square integrable and has all second-variable coefficients zero. Intersect the countably many full-measure sets and use one-dimensional completeness once more. For levels at most $50$ it then suffices to list the sums of the positive squares $1,4,9,16,25,36,49$. No smaller level uses two distinct unordered pairs.

The proof uses [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md), [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md) and [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=383), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3.2, Example 13.3.1, the separated formula (13.3.1) and part (j), printed p. 373. The exact multiplicity count uses the positive-index Dirichlet box count of Theorem 13.2.2(i), p. 365.
