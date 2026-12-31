# Repeated roots of a Pell term come from new parts at divisor indices

**Lemma (Kalaydzhieva, §2.2, opening paragraph, p. 8).** Let $D\in\mathbb C[t]$ be nonconstant and nonsquare, and let $(u,v)\in\mathbb C[t]^2$ solve $u^2-Dv^2=1$ with $v\ne 0$ of least possible degree. For each positive integer $j$, define $u_j,v_j\in\mathbb C[t]$ by $u_j+v_j\sqrt D=(u+v\sqrt D)^j$. Let $v_1^{\mathrm{new}}=v$ and, for $j>1$, let $v_j^{\mathrm{new}}=\Psi_j(u)$, where $\Psi_j$ is the [primitive cosine factor](new-pell-part-and-divisor-product.md) of index $j$. This is the normalization of the [new part](new-part.md) of $v_j$, which consists of the linear factors $t-\alpha$ of $v_j$ that divide no $v_i$ with $1\le i<j$, each with its multiplicity in $v_j$.

For every positive integer $n$ and every $\alpha\in\mathbb C$, the point $\alpha$ is a repeated root of $v_n$ if and only if it is a repeated root of $v_m^{\mathrm{new}}$ for a unique positive divisor $m$ of $n$.

The same holds with the monic convention, in which $\widetilde v_j\in\mathbb C[t]$ is the monic product of the linear factors $t-\alpha$ of $v_j$ that divide no $v_i$ with $1\le i<j$, each with its multiplicity in $v_j$, and $\widetilde v_j=1$ if there are no such factors. Indeed, $\widetilde v_j$ is $v_j^{\mathrm{new}}$ divided by its leading coefficient, so the two have the same roots with the same multiplicities.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Factors appearing for the first time in a Pell solution](new-part.md)
- [Primitive cosine factors of the polynomial Pell sequence](new-pell-part-and-divisor-product.md)

## Proof depends on

- [Primitive cosine factors of the polynomial Pell sequence](new-pell-part-and-divisor-product.md)
- [Different Pell indices select disjoint root sets](distinct-new-fibers.md)

## Proof

Set $a=u+v\sqrt D$ and $b=u-v\sqrt D$. Conjugating the defining power gives $a^n-b^n=2v_n\sqrt D$. Factor the difference of powers as $\prod_{\xi^n=1}(a-\xi b)$, where $\xi$ ranges over complex roots of unity. The factor for $\xi=1$ is $2v\sqrt D$. After canceling $2\sqrt D$, group the remaining factors by the exact order $m$ of $\xi$ (the least positive integer with $\xi^m=1$). This gives

$$
v_n=v\prod_{\substack{m\mid n\\m>1}} P_m,\qquad P_m=\prod_{\xi\,\text{of exact order }m}(a-\xi b).
$$

To identify these groups in $\mathbb C[t]$, note that $P_2=a+b=2u$. For $m>2$, partition the roots of exact order $m$ into pairs $\{\xi,\xi^{-1}\}$, taking $\xi=\exp(2\pi i r/m)$ for integers $r$ with $1\le r<m/2$ and $\gcd(r,m)=1$. Since $ab=1$ and $a+b=2u$, each pair contributes

$$
(a-\xi b)(a-\xi^{-1}b)=(2u)^2-(2+\xi+\xi^{-1})=(2u)^2-4\cos^2(\pi r/m).
$$

The two linear factors in $u$ correspond to $r$ and $m-r$. Thus the [primitive cosine factors](new-pell-part-and-divisor-product.md) of $P_m$, for every $m>1$, are $2u-2\cos(\pi r/m)$ for $1\le r<m$ and $\gcd(r,m)=1$. The Pell identity and nonconstancy of $D$ make $u$ nonconstant, so these are nonzero polynomials.

The primitive cosine lists for distinct $m$ are disjoint, and a root $\alpha$ of $v$ has $u(\alpha)=\pm1$, outside every such list. Therefore the factors $v$ and $P_m$ have pairwise disjoint root sets. The product formula now shows that a root of $P_m$ occurs precisely at indices divisible by $m$. It first occurs in $v_m$, where its multiplicity is exactly its multiplicity in $P_m$. Collecting the factors $2$ in the cosine factors gives $P_m=\Psi_m(u)=v_m^{\mathrm{new}}$ for $m>1$, while $v_1^{\mathrm{new}}=v$. Hence $v_n=\prod_{m\mid n}v_m^{\mathrm{new}}$ exactly. With the monic convention, $v_n$ is a nonzero constant times $\prod_{m\mid n}\widetilde v_m$.

At any root of $v_n$, exactly one factor in this product contributes to its multiplicity. The root is repeated in $v_n$ exactly when it is repeated in that unique new part.

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), Proc. Amer. Math. Soc. 150 (2022), 3771–3785; arXiv:2101.12180v1, §1, equation (3), p. 5; §2.2, opening paragraph, p. 8, and proof of Theorem 2.3, pp. 8–9.
