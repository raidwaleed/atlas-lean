# Ancestor counts under nth-cousin mating and n-anacci numbers

**Model.** For an integer $g \geq 1$ let the sequence $A_t = A_t^{(g)}$, $t \geq 0$, be given by

$$A_t=\begin{cases}2^t,&0\le t\le g,\\ 2A_{t-1}-A_{t-g},&t\ge g+1.\end{cases}$$

For an integer $n \geq 1$ put $Q_n(z) = 1 - z - z^2 - \dots - z^n$ and let $F_n(z) = z/Q_n(z)$, the generating function of the $n$-anacci numbers. Put $F_0(z) = z$.

**1 ($n$-anacci form).** For $g \geq 2$ and $t \geq g+1$,

$$A_t=\sum_{i=1}^{g-1}A_{t-i}+2,$$

an inhomogeneous $n$-anacci recurrence with $n = g - 1$.

**2 (second cousins).** For $g = 3$ and $t \geq 1$, $A_t = 2f_{t+2} - 2$, where $f$ is the Fibonacci sequence with $f_0 = 0$ and $f_1 = 1$.

**3 (generating function).** For $g \geq 1$ the formal power series $G_g(z) = \sum_{t\ge0} A_t z^t$ satisfies

$$(1 - 2z + z^g)\,G_g(z) = 1 + z^g, \qquad z(1-z)\,G_g(z) = (1 + z^g)\,F_{g-1}(z) .$$

**4 (growth rates).** For every $n \geq 1$ the polynomial $Q_n$ has a positive root $c_n$, and every other complex root of $Q_n$ has a strictly larger modulus. So $c_n$ is the singularity of $F_n$ of smallest modulus. Moreover $c_{n+1} < c_n$ for every $n \geq 1$, and $c_n \to \frac12$ as $n \to \infty$. For $n \geq 1$ and $g = n + 1$, the asymptotic growth rate of the number of ancestors (in the model under Remarks) is

$$\lim_{t\to\infty} \frac{A_t}{A_{t-1}} = \frac{1}{c_n} .$$

These growth rates increase strictly with the degree of cousinship $n \geq 1$ and tend to the outbred value $2$ as $n \to \infty$.

See [Generating function of the Fibonacci $m$-step numbers](../../../NumberTheory/linear-recurrences/higher-order-sequences/k-generalized-fibonacci-numbers/fib-step-gf.md) for the power series whose coefficients are the $n$-anacci numbers, and [Clearing the Fibonacci step generating-function denominator](../../../NumberTheory/linear-recurrences/higher-order-sequences/k-generalized-fibonacci-numbers/one-sub-sum-x-pow-mul-fib-step-gf.md) for the identity $Q_n(z)\,F_n(z) = z$ for this series.

## Remarks

The source's claims beyond the statement above. In Lachance's model, $A_t$ is the number of distinct genealogical ancestors of an individual $t$ generations back in a large biparental population with equal sex ratio in which every mating is between $n$th cousins, where $g = n + 1$ and $n \geq 0$ ($n = 0$ is sibling mating). So, in the idealised model, in which there are no common ancestors beyond those that the shared pairs force, each mating pair shares one ancestral pair $g$ generations earlier, and each new generation doubles the ancestors except that the shared pairs are counted only once.

For $n=0$ the count stays at $2$ for $t \geq 1$ and for $n=1$ it grows linearly ($A_t=2t$ for $t \geq 1$), so only $n\ge2$ gives exponential growth below the outbred rate.

## Proof sketch

(outline; not compared with the source's proof)

The recursion says that $A_t-A_{t-1}=A_{t-1}-A_{t-g}$, and telescoping the original recursion over $g-1$ steps yields the $n$-anacci form, the constant $2$ coming from the initial segment $2^t$. Multiplying the recursion by $z^t$ and summing gives the rational generating function; since $1-2z+z^g=(1-z)(1-z-\dots-z^{g-1})$, the denominator factors through the $n$-anacci polynomial, so for $n\ge2$ $A_t$ grows like $c_n^{-t}$. The smallest root $c_n$ of $1-z-\dots-z^n$ decreases in $n$ because each added term makes the polynomial smaller on $(0,1)$, and $c_n\to\frac12$ since $\sum_{k\ge1}z^k=1$ at $z=\frac12$.

## Sources

- E. Heinrich Mora and N. A. Rosenberg, "An $n$th-cousin mating model and the $n$-anacci numbers", The Fibonacci Quarterly 64 (2026), 270–280, <https://doi.org/10.1080/00150517.2025.2581296>. Numbering as in the preprint arXiv:2506.16577v1, <https://arxiv.org/abs/2506.16577v1>: Propositions 1, 3, 4 and Corollary 2.
