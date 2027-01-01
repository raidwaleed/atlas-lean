# Bounds for palindrome reciprocal sums at each length

For an integer $b\ge2$, write $s_{b,d}$ for the [sum of reciprocals of positive $d$-digit base-$b$ palindromes](palindrome-reciprocal-blocks.md), with no leading zeros. Put

$$x_b=\sum_{m=1}^{b-1}\frac1m,\qquad y_b=\sum_{m=b}^{b^2-1}\frac1m,\qquad z_b=\sum_{m=b+1}^{b^2}\frac1m.$$

The first two sums are $s_{b,1}=x_b$ and $s_{b,2}=x_b/(b+1)$. For three digits,

$$\frac{y_b}{b}-\frac{x_b}{b^3}\le s_{b,3}\le\frac{y_b}{b}.$$

For every integer $d\ge4$,

$$\frac{z_b}{b^{\lfloor d/2\rfloor}}\le s_{b,d}\le\frac{y_b}{b^{\lfloor d/2\rfloor}}.$$

## Proof sketch

Let $h=\lfloor d/2\rfloor$. A positive integer has exactly $d$ digits when it lies between $b^{d-1}$ and $b^d-1$, by the [power threshold for the digit length](digit-length-power-threshold.md). A $d$-digit palindrome $n$ is determined by its first $d-h$ digits, that is, by $p=\lfloor n/b^h\rfloor$. Every integer $p$ with $b^{d-h-1}\le p < b^{d-h}$ occurs for exactly one palindrome, which agrees with the [number of palindromes of one length](palindrome-count-by-length.md), $(b-1)b^{d-h-1}$.

*One and two digits.* For $d=1$ the palindromes are $1,\dots,b-1$. For $d=2$ they are $(b+1)a$ with $1\le a\le b-1$.

*Three digits.* Here $n=bm+a$, where $m=p$ runs over $b,\dots,b^2-1$ and $a$ is the first digit of $m$. So $1/n\le 1/(bm)$. Since $n\ge bm$ and $m\ge ab$,

$$\frac1{bm}-\frac1n=\frac{a}{bm\,n}\le\frac{a}{(bm)^2}\le\frac{a}{(ab^2)^2}=\frac1{ab^4}.$$

Each first digit $a$ belongs to $b$ values of $m$. So these differences add up to at most $x_b/b^3$.

*Four or more digits.* Let $m$ be the number formed by the first two digits, so $b\le m\le b^2-1$. The palindromes that begin with $m$ satisfy $mb^{d-2}\le n<(m+1)b^{d-2}$, and there are $b^{d-h-2}$ of them, since $d-h\ge2$. So the sum of their reciprocals lies between $1/((m+1)b^h)$ and $1/(mb^h)$. Adding over $m$ gives the two bounds.

## Sources

- Phakhinkon Phunphayap and Prapanpong Pongsriiam, [*Reciprocal Sum of Palindromes*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Pongsriiam/pong32.pdf#page=2), Journal of Integer Sequences 22 (2019), Article 19.8.6, §2, notation on p. 2, Theorem 1 and its proof on pp. 3–4, and the first two lengths in the proof of Theorem 2 on p. 4.
