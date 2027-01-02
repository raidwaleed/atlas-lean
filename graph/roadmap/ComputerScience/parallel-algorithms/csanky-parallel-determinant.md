# Csanky's theorem: polynomial-size arithmetic circuits of depth $O(\log^2 n)$ for the determinant in characteristic $0$

There is an absolute constant $C$ with the following property. Let $n \ge 2$ be an integer and let $K$ be a field whose characteristic is $0$ or greater than $n$. Then there is an [arithmetic circuit](../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md) over $K$, with gates for addition, subtraction and multiplication of two operands and with no division gate, whose inputs are the $n^2$ entries of a matrix $A \in K^{n \times n}$ and whose outputs are the coefficients $c_1, \dots, c_n$ of the characteristic polynomial

$$\det(t I - A) = t^n + c_1 t^{n-1} + \cdots + c_{n-1} t + c_n .$$

It has at most $C n^4$ gates, and each path in it goes through at most $C (\log_2 n)^2$ gates.

Since $\det A = (-1)^n c_n$, one more multiplication by a constant gives the determinant of $A$.

## Expansion

One product of two $n \times n$ matrices takes $O(n^3)$ gates and depth $O(\log n)$. The circuit computes $A, A^2, \dots, A^n$ by repeated doubling, with fewer than $n$ matrix products in $O(\log n)$ rounds, and then the traces $s_k$ of $A^k$. Newton's identities $s_k + c_1 s_{k-1} + \cdots + c_{k-1} s_1 + k c_k = 0$ for $1 \le k \le n$ form a triangular linear system for the $c_k$. After division of the $k$-th equation by $k$, which is multiplication by a constant of $K$, its matrix is $I + N$ with $N^n = 0$, and the inverse of $I + N$ is a product of $O(\log n)$ matrices $I + (-N)^{2^i}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Csanky's article for the parallel computation of the characteristic polynomial and of the determinant, compare the statement with it, the assumption on the characteristic included, and give the place.

## Depends on

- [Arithmetic circuit](../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md)

## Proof depends on

None.

## Sources

- L. Csanky, "Fast parallel matrix inversion algorithms", *SIAM Journal on Computing* 5(4) (1976), 618–623 (not read; unverified).
