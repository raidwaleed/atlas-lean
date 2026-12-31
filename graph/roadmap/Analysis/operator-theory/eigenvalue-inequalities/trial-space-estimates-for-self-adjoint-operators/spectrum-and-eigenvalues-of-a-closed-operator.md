# Spectrum of an operator with a domain

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $H$ be a normed space over $\mathbb K$, let $D\subseteq H$ be a linear subspace, called the domain, and let $A:H\to H$ be a linear map, of which only the values on $D$ matter. The spectrum of $A$ with domain $D$ is the complement

$$
\sigma(A)=\mathbb K\setminus\rho(A)
$$

of the [resolvent set](resolvent-set-of-an-operator-with-a-domain.md) $\rho(A)$ of $A$ with domain $D$. Here $\lambda\in\rho(A)$ means that there is a bounded linear operator $R:H\to H$ with values in $D$ such that $\lambda Rx-A(Rx)=x$ for every $x\in H$ and $R(\lambda x-Ax)=x$ for every $x\in D$.

See [Eigenvalues of an operator with a domain](eigenvalues-of-an-operator-with-a-domain.md) for the point spectrum.

## Remarks

- Every linear map $T:D\to H$ extends to a linear map $A:H\to H$, and the spectrum does not depend on the extension. So the definition applies to every linear operator $T:D(T)\to H$ with domain $D(T)\subseteq H$, for instance to a closed, densely defined operator in a Hilbert space.
- Every eigenvalue lies in the spectrum: if $\lambda\in\rho(A)$ and $x\in D$ satisfies $Ax=\lambda x$, then $x=R(\lambda x-Ax)=0$.

These remarks are not part of the definition.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §2.4, (2.69)–(2.70) and the definition immediately following (2.70), p. 83, for a closed, densely defined operator in a separable complex Hilbert space. The standing separability convention is in §1.2, p. 48.
