# An algebraic identity for the mass counterterm of the $\Phi^4_3$ model

Let $\mathcal A$ be the commutative polynomial algebra over $\mathbb R$ in the variables $\Psi$, $\mathcal I(\Psi)$, $\mathcal I(\Psi^2)$, $\mathcal I(\Psi^3)$, $X_1$, $X_2$, $X_3$, graded by the homogeneities of the [$\Phi^4_3$ structure](negative-homogeneity-symbols-of-the-phi4-3-structure.md) with $0<\kappa<\frac1{14}$:

$$
|\Psi|=-\tfrac12-\kappa,\quad|\mathcal I(\Psi)|=\tfrac32-\kappa,\quad|\mathcal I(\Psi^2)|=1-2\kappa,\quad|\mathcal I(\Psi^3)|=\tfrac12-3\kappa,\quad|X_i|=1 .
$$

Let $c_1,c_2\in\mathbb R$ and write $J=\mathcal I(\Psi^3)-3c_1\mathcal I(\Psi)$. Define a linear map $M$ on the span of the following products by

$$
\begin{aligned}
&M\mathbf 1=\mathbf 1,\qquad M\Psi=\Psi,\qquad M\Psi^2=\Psi^2-c_1,\qquad M\Psi^3=\Psi^3-3c_1\Psi,\qquad M(\Psi^2X_i)=(\Psi^2-c_1)X_i,\\
&M(\mathcal I(\Psi^3)\Psi)=J\,\Psi,\qquad M(\mathcal I(\Psi^2)\Psi^2)=\mathcal I(\Psi^2)(\Psi^2-c_1)-c_2,\\
&M(\mathcal I(\Psi^3)\Psi^2)=J\,(\Psi^2-c_1)-3c_2\Psi .
\end{aligned}
$$

For real numbers $\varphi,\varphi_1,\varphi_2,\varphi_3$ let $N$ be the part of nonpositive homogeneity of the [cube $U^3$](negative-part-of-the-cube-in-the-phi4-3-structure.md),

$$
N=\Psi^3+3\varphi\Psi^2-3\,\mathcal I(\Psi^3)\Psi^2-9\varphi\,\mathcal I(\Psi^2)\Psi^2+3\sum_i\varphi_i\Psi^2X_i+3\varphi^2\Psi-6\varphi\,\mathcal I(\Psi^3)\Psi+\varphi^3\mathbf 1,
$$

and let $\widehat U=\Psi+\varphi-J-3\varphi\,\mathcal I(\Psi^2)+\sum_i\varphi_iX_i$. Then

$$
M(N)=\widehat U^3-(3c_1-9c_2)\,\widehat U+\text{terms of positive homogeneity}.
$$

In particular, let $e:\mathcal A\to\mathbb R$ be an algebra homomorphism that maps all variables except $\Psi$ to $0$, and let $u=e(\widehat U)=e(\Psi)+\varphi$. Then

$$
-e(M(N))=-u^3+(3c_1-9c_2)\,u .
$$

The right side has the form of the right side of the renormalized equation of the [dynamic $\Phi^4_3$ model](phi4-3-local-well-posedness-via-regularity-structures.md) without the noise, with the factor $3$ for $c_1$ and the factor $-9$ for $c_2$. The statement itself is only about the algebra $\mathcal A$: the map $M$ is defined by the table, and the homomorphism $e$ is a hypothesis. It does not say that $M$ is the renormalization map of the model, that a model gives such a homomorphism, or which counterterms occur in the equation of the reconstructed solution.

## Depends on

- [Symbols of negative homogeneity in the $\Phi^4_3$ regularity structure](negative-homogeneity-symbols-of-the-phi4-3-structure.md)
- [The solution and its cube in the $\Phi^4_3$ structure, up to homogeneity zero](negative-part-of-the-cube-in-the-phi4-3-structure.md), for $N$

## Proof depends on

- [Symbols of negative homogeneity in the $\Phi^4_3$ regularity structure](negative-homogeneity-symbols-of-the-phi4-3-structure.md), only for the homogeneities; the rest is an expansion in $\mathcal A$

## Related results

- [Gaussian model convergence and the BCCH renormalized SPDE theorem](bphz-convergence-and-renormalized-spde-equation.md), for the counterterms of a general equation

## Expansion

The connection with the model is a goal for further pages:

- show that the table for $M$ describes the action of an element of the [renormalization group](bhz-renormalization/README.md) with two constants on these symbols, and compare it with the renormalization map in the article cited below;
- state the assumptions on an [admissible model](admissible-models-for-a-regularity-structure.md) of a smooth noise, multiplicativity among them, under which the evaluation at the base point gives a homomorphism $e$ as above, and find the values of the renormalized model at the base point in terms of $e$ and $M$;
- derive the equation of the reconstructed solution from this.

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, [Springer](https://doi.org/10.1007/s00222-014-0505-4), Section 9.4 (not read; unverified): background, for the renormalized equation of the $\Phi^4_3$ model.
- The identity in this form and its proof are derived here.
