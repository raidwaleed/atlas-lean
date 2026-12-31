# Rank-one square-zero resolvent block

Let $T$ be a [bounded linear operator](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) with one-dimensional range on a complex [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$, with $T^2=0$. Take the inner product linear in the second argument and put $a=\|T\|$. Then $a>0$, and there are [orthonormal](../../../hilbert-spaces/separable-hilbert-spaces/orthonormal-family.md) vectors $e,f$ such that

$$
Tx=a\langle f,x\rangle e\qquad(x\in H).
$$

Thus $Tf=ae$ and $T$ vanishes on $f^\perp$. The spectrum of $T$ is $\{0\}$. For $z\in\mathbb C\setminus\{0\}$ the resolvent is

$$
(T-zI)^{-1}=-z^{-1}I-z^{-2}T.
$$

On $M=\operatorname{span}\{e,f\}$ its matrix in the ordered basis $(e,f)$ is $-z^{-2}\begin{pmatrix}z&a\\0&z\end{pmatrix}$. On the [orthogonal complement](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md) $M^\perp$ it is multiplication by $-1/z$.

## Proof sketch

For a unit vector $e$ spanning the range, the functional $L$ defined by $Tx=L(x)e$ has norm $a$. Its representing vector is $af$ for a unit vector $f$.

By [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md), $T^2=L(e)T$. Since $T^2=0$ and $T\ne0$, this forces $L(e)=0$, giving orthogonality. The spectrum of $x\mapsto L(x)e$ with $L(e)=0$ is $\{0\}$. Multiplying the proposed inverse by $T-zI$ in either order gives $I-z^{-2}T^2=I$.

The proof uses [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md) and [Spectrum of $x \mapsto f(x)\,y$ when $f(y) = 0$](spectrum-smul-right-of-apply-eq-zero.md).

## Sources

The block reduction and inverse formula are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), (2.69)–(2.71), printed p. 83 (not read; unverified): the resolvent convention only.
