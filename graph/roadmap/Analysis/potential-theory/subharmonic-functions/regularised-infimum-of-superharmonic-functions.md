# Lower semicontinuous regularisation of the infimum of a family of superharmonic functions

Let $n \ge 1$ and let $\Omega \subseteq \mathbb{R}^n$ be open. Here a function $u : \Omega \to (-\infty, +\infty]$ is called *superharmonic* if it is lower semicontinuous and satisfies the comparison principle: whenever $V$ is an open set whose closure $\overline V$ is compact and contained in $\Omega$, and $h : \overline V \to \mathbb{R}$ is continuous, [harmonic](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md) on $V$ and at most $u$ on $\partial V$, then $h \le u$ on $V$. For real-valued $u$ this is the definition in [Superharmonic functions](../perron-method-and-harmonic-measure/is-superharmonic-on.md).

Let $\mathcal{F}$ be a nonempty family of superharmonic functions on $\Omega$ that is locally bounded below: every point of $\Omega$ has a neighbourhood $N \subseteq \Omega$ and a real number $c$ such that $u \ge c$ on $N$ for every $u \in \mathcal{F}$. For $x \in \Omega$ put

$$w(x) = \inf_{u \in \mathcal{F}} u(x), \qquad \widehat w(x) = \sup_{r > 0}\ \inf\{w(y) : y \in \Omega,\ |y - x| < r\}.$$

The function $\widehat w$ is the lower semicontinuous regularisation of $w$. It takes values in $(-\infty, +\infty]$, it satisfies $\widehat w \le w$, and it is superharmonic. If every $u \in \mathcal{F}$ is real-valued, then $\widehat w$ is real-valued.

## Expansion

*Values.* The point $x$ itself is one of the points $y$ in the definition, so $\widehat w(x) \le w(x)$. If $u \ge c$ on a neighbourhood of $x$ for every $u \in \mathcal{F}$, then $w \ge c$ there, so $\widehat w(x) \ge c > -\infty$. If the members of $\mathcal{F}$ are real-valued, then $\widehat w(x) \le w(x) < +\infty$, because $\mathcal{F}$ is not empty.

*Lower semicontinuity.* Let $a < \widehat w(x)$ be real. There are $r > 0$ and $b > a$ such that $w(y) \ge b$ for every $y \in \Omega$ with $|y - x| < r$. If $z \in \Omega$ and $|z - x| < r$, then the points $y$ with $|y - z| < r - |z - x|$ satisfy $|y - x| < r$, so $\widehat w(z) \ge b > a$.

*Comparison.* Let $V$ and $h$ be as in the definition, with $h \le \widehat w$ on $\partial V$. For every $u \in \mathcal{F}$ we have $\widehat w \le w \le u$, so $h \le u$ on $\partial V$, and therefore $h \le u$ on $V$. Taking the infimum over $u$ gives $h \le w$ on $V$. Now let $x \in V$ and $\varepsilon > 0$. Since $V$ is open and $h$ is continuous, there is $r > 0$ such that every $y$ with $|y - x| < r$ lies in $V$ and satisfies $h(y) > h(x) - \varepsilon$. For these $y$ also $w(y) \ge h(y) > h(x) - \varepsilon$, so $\widehat w(x) \ge h(x) - \varepsilon$. As $\varepsilon > 0$ was arbitrary, $h(x) \le \widehat w(x)$. This proof is not part of the statement.

- Source-check: look in the book of Armitage and Gardiner for the regularisation of the infimum of a family of superharmonic functions, compare the statement and the definition of a superharmonic function with it and give the place.

## Depends on

- [Superharmonic functions](../perron-method-and-harmonic-measure/is-superharmonic-on.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

None.

## Sources

- D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in Mathematics, Springer, 2001 (not read; unverified).
