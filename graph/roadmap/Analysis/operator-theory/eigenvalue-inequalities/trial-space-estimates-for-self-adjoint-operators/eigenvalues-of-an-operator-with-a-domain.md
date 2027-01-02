# Eigenvalues of an operator with a domain

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $H$ be a normed space over $\mathbb K$, let $D\subseteq H$ be a linear subspace, called the domain, and let $A:H\to H$ be a linear map, of which only the values on $D$ matter. A number $\lambda\in\mathbb K$ is called an eigenvalue of $A$ with domain $D$ when there is an $x\in D$ with $x\ne0$ and

$$
Ax=\lambda x.
$$

The set of the eigenvalues is called the point spectrum of $A$ with domain $D$.

See [Spectrum of an operator with a domain](spectrum-and-eigenvalues-of-a-closed-operator.md) and [Resolvent set of an operator with a domain](resolvent-set-of-an-operator-with-a-domain.md).

## Remarks

- Such an $x$ is called an eigenvector of $A$ for $\lambda$. The solutions $x\in D$ of $Ax=\lambda x$ form a linear subspace, the eigenspace, and its dimension is called the (geometric) multiplicity of the eigenvalue $\lambda$. An $x\notin D$ with $Ax=\lambda x$ plays no role.
- Every linear map $T:D\to H$ extends to a linear map $A:H\to H$, and the eigenvalues do not depend on the extension. So the definition applies to every linear operator $T:D(T)\to H$ with domain $D(T)\subseteq H$.
- For $D=H$ these are the [eigenvalues of the linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $A$.

These remarks are not part of the definition.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, <https://doi.org/10.1090/gsm/157>, §2.4, (2.69)–(2.70) and the definition immediately following (2.70), p. 83, for a closed, densely defined operator in a separable complex Hilbert space.
