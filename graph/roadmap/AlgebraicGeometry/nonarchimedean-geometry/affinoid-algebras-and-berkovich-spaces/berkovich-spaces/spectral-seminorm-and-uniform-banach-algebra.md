# Spectral seminorm and uniform Banach algebra

The spectral seminorm of an element $f$ in a non-Archimedean $k$-Banach algebra $A$ is $\rho(f) = \lim_{n \to \infty} \|f^n\|^{1/n}$, which is the largest power-multiplicative seminorm bounded by $\|\cdot\|$.

Let $(A, \|\cdot\|)$ be a [non-Archimedean $k$-Banach algebra](nonarchimedean-banach-algebra.md) over a complete non-Archimedean field $(k, |\cdot|)$. So $A$ is commutative with unit, its norm is complete, ultrametric and submultiplicative, $\|af\| = |a| \|f\|$ for $a \in k$ and $f \in A$, and $\|1\| = 1$ if $A \ne 0$. For each $f \in A$ the following limit exists:

$$\rho(f) = \lim_{n \to \infty} \|f^n\|^{1/n} = \inf_{n \ge 1} \|f^n\|^{1/n} \in [0, \|f\|].$$

The function $\rho : A \to \mathbb{R}_{\ge 0}$ is a **power-multiplicative** non-Archimedean $k$-algebra seminorm: for all $f, g \in A$, $a \in k$, and $m \ge 1$,

$$\rho(f + g) \le \max(\rho(f), \rho(g)), \quad \rho(fg) \le \rho(f)\rho(g), \quad \rho(f^m) = \rho(f)^m, \quad \rho(af) = |a|\rho(f),$$

and $\rho(1) = 1$ if $A \ne 0$. It is the largest one in the following sense. Let $N : A \to \mathbb{R}_{\ge 0}$ be a power-multiplicative ring seminorm: $N(0) = 0$, $N(-f) = N(f)$, $N(f + g) \le N(f) + N(g)$, $N(fg) \le N(f) N(g)$ and $N(f^m) = N(f)^m$ for all $f, g \in A$ and $m \ge 1$. If $N(f) \le \|f\|$ for all $f \in A$, then $N(f) \le \rho(f)$ for all $f \in A$.

An element $f \in A$ is **power-bounded** if $\sup_{n \ge 0} \|f^n\| < \infty$ (implying $\rho(f) \le 1$) and **topologically nilpotent** if $\lim_{n \to \infty} \|f^n\| = 0$ (equivalently $\rho(f) < 1$). The algebra $A$ is **uniform** if $\rho$ is a norm equivalent to $\|\cdot\|$ on $A$; in particular, every uniform $k$-Banach algebra is reduced.

## Proof sketch

*The limit.* The sequence $\|f^n\|$ is submultiplicative (if some $\|f^n\|$ is $0$, all later ones are $0$), so by Fekete's lemma its $n$-th roots converge to their infimum.

*The seminorm.* From $\|(fg)^n\| \le \|f^n\| \|g^n\|$, from $\|f^{mn}\|^{1/n} = \bigl(\|f^{mn}\|^{1/(mn)}\bigr)^m$ and from $\|(af)^n\| = |a|^n \|f^n\|$ one gets the three last rules. For the first one let $M > \max(\rho(f), \rho(g))$. There is a $C$ with $\|f^j\| \le C M^j$ and $\|g^j\| \le C M^j$ for all $j \ge 0$. The norm is ultrametric, so an integer multiple of an element has no larger norm than the element, and the binomial formula gives $\|(f + g)^n\| \le C^2 M^n$. Hence $\rho(f + g) \le M$.

*The largest one.* If $N$ is as above, then $N(f) = N(f^n)^{1/n} \le \|f^n\|^{1/n}$ for all $n \ge 1$.

*Bounded powers and nilpotence.* If $\|f^n\| \le C$ for all $n$, with $C > 0$, then $\rho(f) \le \lim C^{1/n} = 1$. If $\|f^n\| \to 0$, then $\|f^n\| < 1$ for some $n \ge 1$, so $\rho(f) \le \|f^n\|^{1/n} < 1$. Conversely, if $\rho(f) < r < 1$, then $\|f^n\| \le r^n$ for all large $n$.

*Uniform algebras.* If $f^m = 0$ with $m \ge 1$, then $\rho(f)^m = \rho(f^m) = 0$. If $\rho$ is a norm, then $f = 0$.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 1.3, pp. 17–19.
- Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261, Springer, 1984 ([doi:10.1007/978-3-642-52229-1](https://doi.org/10.1007/978-3-642-52229-1)), Section 1.3.2 (Proposition 1) and Section 6.2.1.
