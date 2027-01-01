# Schönhage's asymptotic sum inequality

Let $F$ be a field, let $p < r$ be natural numbers, and let $n_i, m_i, k_i$ be natural numbers for $1 \le i \le p$. Suppose the direct sum $\bigoplus_{i=1}^{p} \langle n_i, m_i, k_i \rangle$ of matrix multiplication tensors over $F$ has border rank at most $r$. Then the matrix multiplication exponent $\omega = \omega(F)$ satisfies

$$
\sum_{i=1}^{p} (n_i m_i k_i)^{\omega/3} \le r.
$$

See [Matrix multiplication tensor](../matrix-multiplication-exponent/matrix-multiplication-tensor.md), [Direct sum of tensors](tensor-direct-sum.md), [Tensor border rank at most `r`](has-tensor-border-rank-at-most.md) and [Matrix multiplication exponent](../matrix-multiplication-exponent/matrix-multiplication-exponent.md) for the notions used, and [Schönhage's 1981 bound on the matrix multiplication exponent](../matrix-multiplication-exponent/schonhage1981-upper.md) for a numerical bound on the exponent of the arithmetic-circuit model.

## Proof sketch

A block with a zero dimension adds $0$ to the sum and can be deleted, so let all dimensions be positive; if no block is left, the sum is $0$. Otherwise take the $N$-th tensor power of the direct sum. By the multinomial theorem it is a direct sum of matrix multiplication tensors, in which a product shape can occur many times, and the number of shapes is at most polynomial in $N$. Border rank is submultiplicative, so the power has border rank at most $r^N$, and a border rank bound degenerates into a rank bound with polynomial overhead in $N$. Group the copies of a shape $\langle a, b, c\rangle$ for which the number $M$ of copies times $(abc)^{\omega/3}$ is largest. If $M$ copies of $\langle a, b, c\rangle$ have rank at most $R$, then a recursive block algorithm gives $(abc)^{\omega/3} \le \lceil R/M \rceil$, and $M \le R$, so $M (abc)^{\omega/3} \le 2R$. Hence the $N$-th power of the sum is at most $r^N$ times a polynomial in $N$, and the inequality follows as $N \to \infty$.

## Sources

- A. Schönhage, "Partial and total matrix multiplication", SIAM Journal on Computing 10 (1981) 434-455.
