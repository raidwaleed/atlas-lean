# Log-convexity of the binomial convolution

Let $\sum_{n\ge0}a_nx^n$ and $\sum_{n\ge0}b_nx^n$ be real formal power series. Suppose $a_n,b_n>0$ for every $n\ge0$ and both coefficient sequences are log-convex:

$$a_n^2\le a_{n-1}a_{n+1},\qquad b_n^2\le b_{n-1}b_{n+1}\qquad(n\ge1).$$

Define their binomial convolution by

$$u_n=\sum_{k=0}^{n}\binom{n}{k}a_k b_{n-k}\qquad(n\ge0).$$

Then $(u_n)_{n\ge0}$ is log-convex: $u_n^2\le u_{n-1}u_{n+1}$ for every $n\ge1$.

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://journals.umcs.pl/a/article/download/3944/2853), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, 1–16, Theorem 2.11(5) and its proof, p. 9; see (1.4), p. 2, for log-convexity. The authors credit Davenport and Pólya for the log-convexity of $(u_n)_{n\ge0}$. The form without assumptions on the radii of convergence is derived here.
