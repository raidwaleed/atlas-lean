# Frobenius annihilators and the dimension of a conjugate span

Let $q$ be a prime power, $n\ge 1$ an integer, $F=\mathbb F_q$ and $E=\mathbb F_{q^n}$ containing $F$.
Write $\sigma(x)=x^q$ on $E$. For $f=\sum_i f_i X^i\in F[X]$, put

$$
f(\sigma)x=\sum_i f_i x^{q^i}.
$$

For every $x\in E$ there is a unique monic polynomial $m_x\in F[X]$ such that, for all $f\in F[X]$,

$$
f(\sigma)x=0\quad\Longleftrightarrow\quad m_x\mid f.
$$

This **Frobenius annihilator** divides $X^n-1$ and satisfies

$$
\dim_F\operatorname{span}_F\{x^{q^i}:0\le i<n\}=\deg m_x.
$$

In particular $m_0=1$. For $n\ge 2$ the span has codimension one exactly when
$m_x=(X^n-1)/(X-a)$ for some $a\in F^\times$ with $a^n=1$. The quotient removes just one copy of $X-a$, even for a repeated root.

## Sources

- Lucas Reis, [*Existence results on $k$-normal elements over finite fields*](https://arxiv.org/pdf/1612.05931v3), *Revista Matemática Iberoamericana* **35** (2019), no. 3, 805–822. Locators in arXiv:1612.05931v3: §2.2, Definition 2.9 and the text around it, p. 4, for $m_x$, called there the $\mathbb F_q$-order of $x$; Proposition 2.10, p. 5, for the dimension of the span.
- Reis credits the formula for the dimension to S. Huczynska, G. L. Mullen, D. Panario and D. Thomson, *Existence and properties of $k$-normal elements over finite fields*, *Finite Fields and Their Applications* **24** (2013), 170–183, Theorem 3.2 (not read; unverified).

The form of $m_x$ when the span has codimension one is not stated in §2.2 of Reis; it follows from the degree. The annihilator concerns the action of Frobenius on one vector, not the minimal polynomial of $x$ as a field element.
