# Limits of $C^1$ functions with uniformly Cauchy derivatives on an interval

Let $a,b\in\mathbb R$, and for each $n\in\mathbb N$ let $f_n:\mathbb R\to\mathbb R$ be continuously differentiable on $[a,b]$. Write $f_n'$ for the derivative within $[a,b]$, which is one-sided at the endpoints. Suppose that for every $\varepsilon>0$ there is an $M\in\mathbb N$ such that for all $n,k\ge M$

$$
|f_n(a)-f_k(a)|<\varepsilon\qquad\text{and}\qquad|f_n'(x)-f_k'(x)|<\varepsilon\quad\text{for all }x\in[a,b].
$$

Then there is a function $f:\mathbb R\to\mathbb R$, continuously differentiable on $[a,b]$, such that $f_n\to f$ and $f_n'\to f'$ uniformly on $[a,b]$, where $f'$ is again the derivative within $[a,b]$.

The numbers $a$ and $b$ may come in any order. For $a=b$ the derivative within the one-point set $[a,b]$ is $0$ by convention, and for $b<a$ the interval is empty.

See [Completeness in the function-and-derivative norm on an interval](../../../banach-spaces/normed-spaces/completeness-in-the-function-and-derivative-norm.md) for complex-valued functions and the corresponding Banach space.

## Remarks

- The values need to be Cauchy at the point $a$ only. For $a<b$, a sequence that is Cauchy for the norm $\max_{[a,b]}|g|+\max_{[a,b]}|g'|$ satisfies the hypothesis.
- The values of $f$ on $[a,b]$ are determined, as the limits of the $f_n(x)$.

These remarks are not part of the formal statement.

## Proof sketch

For $b<a$ there is nothing to prove. For $a=b$ the numbers $f_n(a)$ converge, the constant function with their limit as value is a possible $f$, and all derivatives within the point are $0$. Let $a<b$. By the mean value theorem $|f_n(x)-f_k(x)|\le|f_n(a)-f_k(a)|+(b-a)\max_{[a,b]}|f_n'-f_k'|$ for $x\in[a,b]$, so $(f_n)$ and $(f_n')$ are uniformly Cauchy on $[a,b]$ and converge uniformly there to continuous functions $f$ and $g$. In the [integral formula](../../integration/integral-of-a-derivative-on-an-ordered-interval.md) $f_n(x)=f_n(a)+\int_a^xf_n'(s)\,ds$, the error on replacing the integrand by $g$ is at most $(b-a)\max_{[a,b]}|f_n'-g|$. Hence $f(x)=f(a)+\int_a^xg(s)\,ds$. For $h\ne0$ with $x+h\in[a,b]$, the modulus of $(f(x+h)-f(x))/h-g(x)$ is at most the maximum of $|g(s)-g(x)|$ over the $s$ between $x$ and $x+h$, which tends to zero with $h$ by continuity. So $f'=g$ on $[a,b]$.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), version 6.3, Exercise 6.2.7, p. 243, for $a<b$ and a sequence that is Cauchy for the sum of the uniform norms of the function and of its derivative.

## Related topics

- [Interchange of limits and derivatives on a closed interval](has-deriv-within-at-of-tendsto-uniformly.md)
