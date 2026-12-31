# Ball weight for moment-curve decoupling

Let $n\ge0$ be an integer and let $B=B(c_B,R)$ be the ball in $\mathbb R^n$ with centre $c_B\in\mathbb R^n$ and radius $R>0$. Its ball weight is the function

$$
w_B(x)=\left(1+\frac{|x-c_B|}{R}\right)^{-100n},\qquad x\in\mathbb R^n,
$$

where $|x-c_B|$ is the Euclidean distance.

See [Weighted norm for moment-curve decoupling](moment-curve-weighted-norm.md) and [Normalized weighted norm for moment-curve decoupling](moment-curve-normalized-weighted-norm.md) for the norms with this weight, and [Extension operator for the moment curve](moment-curve-extension-operator.md) for the functions to which they are applied.

## Remarks

The weight is positive on all of $\mathbb R^n$ and at most $1$, with $w_B(c_B)=1$. On $B$ it is at least $2^{-100n}$. This is not part of the definition.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 1, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
