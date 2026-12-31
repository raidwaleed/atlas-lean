# Voronoi's congruence for Bernoulli numbers

Let $B_0, B_1, B_2, \dots$ be the Bernoulli numbers, defined by

$$
\frac{x}{e^x - 1} = \sum_{j \ge 0} B_j \frac{x^j}{j!} .
$$

Let $m \ge 2$ be an even integer and write $B_m = U_m / V_m$ with coprime integers $U_m$ and $V_m > 0$. Let $a \ge 1$ and $N \ge 1$ be coprime integers. Then

$$
(a^m - 1)\, U_m \equiv m\, a^{m-1}\, V_m \sum_{j=1}^{N-1} j^{m-1} \Bigl\lfloor \frac{ja}{N} \Bigr\rfloor \pmod N .
$$

For $N = 1$ the sum is empty and has the value $0$.

## Expansion

Let $S = \sum_{j=1}^{N-1} j^m$. The formula for sums of powers and the von Staudt–Clausen theorem give $V_m S \equiv U_m N \pmod{N^2}$. For $1 \le j \le N - 1$ write $ja = q_j N + r_j$ with $q_j = \lfloor ja/N \rfloor$ and $0 \le r_j < N$. Then $(ja)^m \equiv r_j^m + m q_j N (ja)^{m-1} \pmod{N^2}$. Since $a$ is prime to $N$, the $r_j$ are the numbers from $1$ to $N - 1$ in some order, so the sum over $j$ is $a^m S \equiv S + m N a^{m-1} \sum_j j^{m-1} q_j \pmod{N^2}$. Multiply by $V_m$, use the congruence for $V_m S$ and divide by $N$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Ireland and Rosen for Voronoi's congruence, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Von Staudt–Clausen theorem](identities-for-bernoulli-numbers/von-staudt-clausen.md)

## Related topics

- [Kummer's congruence](kummer-congruence.md)

## Sources

- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate Texts in Mathematics 84, Springer-Verlag, 1990 (not read; unverified).
