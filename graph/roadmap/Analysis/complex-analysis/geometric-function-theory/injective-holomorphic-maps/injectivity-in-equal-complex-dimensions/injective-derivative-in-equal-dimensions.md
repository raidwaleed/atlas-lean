# An injective holomorphic map between open sets of equal finite complex dimension has injective derivative

Let $E$ and $F$ be complex normed vector spaces of the same finite dimension, let $U\subseteq E$ be open, and let $f:E\to F$ be a map that is complex differentiable at every point of $U$ and one-to-one on $U$. Then, for every $x\in U$, the complex-linear derivative $Df(x):E\to F$ is one-to-one.

Only the values of $f$ on $U$ matter, and $U$ need not be connected. In dimension zero the statement is trivial.

See [An injective holomorphic map between open sets of equal dimension has nonzero complex Jacobian](jacobian-of-an-injective-holomorphic-map-in-equal-dimensions.md) for the form with a determinant.

## Remarks

- Since $E$ and $F$ have the same finite dimension, each $Df(x)$ is a linear isomorphism.
- The conclusion can fail when the dimension of $F$ is larger than that of $E$: the holomorphic map $z\mapsto(z^2,z^3)$ from $\mathbb C$ to $\mathbb C^2$ is one-to-one, because $z=z^3/z^2$ for $z\ne0$ and only $0$ is sent to $(0,0)$, but its derivative at $0$ is zero.

These remarks are not part of the formal statement.

## Proof sketch

The proof is by induction on the dimension $n$, and $n=0$ is trivial.

- Let $n\ge1$ and suppose first that $Df(x)\ne0$. Choose a linear form $\ell$ on $F$ with $\ell\circ Df(x)\ne0$. Near $x$ the set where $\ell\circ f=\ell(f(x))$ is the image of an open subset of the kernel $K$ of $\ell\circ Df(x)$, which has dimension $n-1$, under a one-to-one holomorphic map whose derivative at the point over $x$ is the inclusion of $K$ in $E$. On this set $f$ takes its values in an affine hyperplane of $F$. So the induction hypothesis applies and says that $Df(x)$ is one-to-one on $K$. A vector that $Df(x)$ sends to zero lies in $K$, so it is zero.
- It remains to show that $Df(x)\ne0$ for every $x\in U$. For $n=1$ this is the theorem in one variable: see [An injective holomorphic map has nonvanishing derivative](../deriv-ne-zero-of-inj-on.md).
- Let $n\ge2$ and suppose that $Df(x)=0$. Let $J$ be the determinant of $Df$ in fixed bases, a holomorphic function on $U$ with $J(x)=0$. By the first step $Df$ vanishes at every zero of $J$ in $U$. If $J$ were zero in a neighbourhood of $x$, then $f$ would be constant near $x$, which is impossible for a one-to-one map. So there is a two-dimensional affine complex plane through $x$ on which $J$ is not identically zero near $x$. In this plane the zero set of $J$ contains the graph of a holomorphic function of one variable on some disc. Along this graph $Df=0$, so $f$ is constant on it, which contradicts injectivity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=43), version 4.5 (December 9, 2026), §1.6, Theorem 1.6.6, pp. 43–45, for open subsets of $\mathbb C^n$.

## Related topics

- [A holomorphic bijection between open sets of equal complex dimension has holomorphic inverse](holomorphic-inverse-in-equal-complex-dimensions.md)
