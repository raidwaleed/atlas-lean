# Incomplete infinite tensor product of Hilbert spaces along unit vectors

Let $(H_k)_{k\ge1}$ be complex Hilbert spaces and let $\Omega_k\in H_k$ be unit vectors. Write $S$ for the set of sequences $x=(x_k)_{k\ge1}$ with $x_k\in H_k$ for every $k$ and $x_k=\Omega_k$ for all but finitely many $k$. For $x,y\in S$, all but finitely many factors of the product $\prod_{k\ge1}\langle x_k,y_k\rangle$ equal $1$, so the product is a finite product.

1. There are a complex Hilbert space $H$ and a map from $S$ to $H$, written $x\mapsto\bigotimes_k x_k$, such that

    $$
    \Bigl\langle\bigotimes_k x_k,\bigotimes_k y_k\Bigr\rangle=\prod_{k\ge1}\langle x_k,y_k\rangle\qquad(x,y\in S)
    $$

    and the linear span of the vectors $\bigotimes_k x_k$ ($x\in S$) is dense in $H$. If a complex Hilbert space $H'$ with a map $x\mapsto\bigotimes'_k x_k$ has the same two properties, exactly one unitary operator $W:H\to H'$ satisfies $W\bigotimes_k x_k=\bigotimes'_k x_k$ for every $x\in S$. The space $H$, determined in this sense, is von Neumann's incomplete infinite tensor product $\bigotimes_{k\ge1}(H_k,\Omega_k)$ of the spaces $H_k$ along the unit vectors $\Omega_k$.
2. If every $H_k$ is separable, then $\bigotimes_{k\ge1}(H_k,\Omega_k)$ is separable.
3. For every $n\ge1$ there is a unitary operator

    $$
    \bigotimes_{k\ge1}(H_k,\Omega_k)\longrightarrow\bigl(H_1\widehat\otimes\cdots\widehat\otimes H_n\bigr)\widehat\otimes\bigotimes_{k>n}(H_k,\Omega_k)
    $$

    sending $\bigotimes_k x_k$ to $(x_1\otimes\cdots\otimes x_n)\otimes\bigotimes_{k>n}x_k$ for every $x\in S$. Here $\widehat\otimes$ is the completed Hilbert tensor product, and $\bigotimes_{k>n}(H_k,\Omega_k)$ is built as in item 1 from the sequence $(H_k,\Omega_k)_{k>n}$.

## Depends on

- [Hilbert space](../../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Completed Tensor Product](../../hilbert-tensor-products/completed-tensor-product.md)

## Proof depends on

- [Dense factor spans generate a dense completed tensor span](../../hilbert-tensor-products/dense-span-completed-tmul.md)

## Expansion

All three items are derived here. A good expansion matches them with a published account of the incomplete infinite tensor product and its finite-stage factorization, with an exact locator, and splits off the factorization in item 3 if a later page needs it alone.

## Sources

- John von Neumann, "On infinite direct products", *Compositio Mathematica* 6 (1939), 1–77, credited for the construction only (not read; unverified). The statements above are derived here.
