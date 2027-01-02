# Positive approximate identity on the circle

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ be the [circle](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md) with length measure $dy$ of total mass $2\pi$. A function on $\mathbb T$ is integrated over the period $[-\pi,\pi]$, where a real number $y$ also stands for its class in $\mathbb T$. A sequence $(K_n)_{n\ge0}$ of functions $K_n:\mathbb T\to\mathbb R$ is called a positive approximate identity when, for every $n$, $K_n(y)\ge0$ for all $y\in\mathbb T$ and $K_n$ is integrable with $\int_{-\pi}^{\pi}K_n(y)\,dy=1$, and, for every $\delta>0$,

$$
\lim_{n\to\infty}\int_{\{y\in[-\pi,\pi]:\ |y|\ge\delta\}}K_n(y)\,dy=0.
$$

## Remarks

The kernels $K_n$ need not be continuous. For $\delta>\pi$ the set in the limit is empty and the integral is $0$. This is not part of the definition.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, Chapter 7, World Scientific, §7.1, Definition 7.1, p. 151, (7.3)–(7.5); the convention on integration over a period is given on p. 149.
