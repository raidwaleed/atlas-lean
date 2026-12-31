# Winding number is constant on complementary components

Let $\gamma:[0,1]\to\mathbb C$ be a closed path, that is, continuous with $\gamma(0)=\gamma(1)$. Suppose it is piecewise $C^1$: some subdivision $0=p_0\le p_1\le\cdots\le p_n=1$ makes $\gamma$ continuously differentiable on each closed piece $[p_{k-1},p_k]$, with one-sided derivatives at the ends of the piece. The derivative may vanish. Write $K=\gamma([0,1])$. For $z\notin K$ the winding number is

$$
n(\gamma;z)=\frac1{2\pi i}\int_\gamma\frac{d\zeta}{\zeta-z}=\frac1{2\pi i}\int_0^1\frac{\gamma'(t)}{\gamma(t)-z}\,dt.
$$

The finitely many times at which $\gamma'$ may not exist do not change the last integral.

The winding number is constant on every connected subset of $\mathbb C\setminus K$. In particular, it is constant on each connected component of $\mathbb C\setminus K$.

## Remarks

For a closed piecewise $C^1$ path $\gamma:[a,b]\to\mathbb C$ with $a\lt b$, the affine change of parameter from $[0,1]$ to $[a,b]$ changes neither the image nor the winding numbers, so the same conclusion holds. This is not part of the formal statement.

## Sources

- Jiří Lebl, "Guide to Cultivating Complex Analysis: Working the Complex Field", textbook, v1.10 (November 5, 2026), §4.1, Propositions 4.1.2–4.1.3, pp. 94–96, https://www.jirka.org/ca/ca.pdf#page=94.
