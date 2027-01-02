# Resolvent set of an operator with a domain

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $H$ be a normed space over $\mathbb K$, let $D\subseteq H$ be a linear subspace, called the domain, and let $A:H\to H$ be a linear map, of which only the values on $D$ matter. The resolvent set $\rho(A)$ of $A$ with domain $D$ is the set of the $\lambda\in\mathbb K$ for which there is a bounded linear operator $R:H\to H$ such that

- $Rx\in D$ and $\lambda Rx-A(Rx)=x$ for every $x\in H$;
- $R(\lambda x-Ax)=x$ for every $x\in D$.

See [Spectrum of an operator with a domain](spectrum-and-eigenvalues-of-a-closed-operator.md) for the complement of this set.

## Remarks

- Every linear map $T:D\to H$ extends to a linear map $A:H\to H$, and the definition does not depend on the extension. So it applies to every linear operator $T:D(T)\to H$ with domain $D(T)\subseteq H$, for instance to a closed, densely defined operator in a Hilbert space.
- A number $\lambda\in\mathbb K$ lies in $\rho(A)$ if and only if $A-\lambda I:D\to H$ is bijective and its inverse, regarded as a map from $H$ to $H$, is bounded. The operator $R$ is then unique, and $R=(\lambda I-A)^{-1}=-(A-\lambda I)^{-1}$. Both $(A-\lambda I)^{-1}$ and, with the other sign convention, $(\lambda I-A)^{-1}$ are called the resolvent of $A$ at $\lambda$.

These remarks are not part of the definition.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, <https://doi.org/10.1090/gsm/157>, §2.4, (2.69)–(2.70) and the definition immediately following (2.70), p. 83, for a closed, densely defined operator in a separable complex Hilbert space.

## Related topics

- [Eigenvalues of an operator with a domain](eigenvalues-of-an-operator-with-a-domain.md)
