# Iterates of a finite-field map defined by a linear translator

**Lemma (Kyureghyan, §2, Lemma 4, p. 6).** Let $K=\mathbb F_q\subseteq E=\mathbb F_{q^n}$, where $q$ is a prime power and $n\ge 1$. Let $f:E\to K$, $\gamma\in E\setminus\{0\}$, and $b\in K$ satisfy $f(x+u\gamma)-f(x)=ub$ for all $x\in E$ and $u\in K$. Define $T:E\to E$ by $T(x)=x+\gamma f(x)$. For every integer $k\ge 1$, the $k$-fold composition $T^k$ satisfies $T^k(x)=x+B_k\gamma f(x)$ for all $x\in E$, where the coefficient $B_k$ lies in $K$ and is given by

$$B_k=\sum_{j=0}^{k-1}(1+b)^j=\begin{cases}k,&b=0,\\ \dfrac{(1+b)^k-1}{b},&b\ne 0.\end{cases}$$

In the first case, $k$ denotes its image in $K$.

The same formulas hold when $K$ is any field and $E$ is any field that is an algebra over $K$, where $u\gamma$ is the product of $\gamma$ with the image of $u$ in $E$; they hold for $\gamma=0$ too, and for $k=0$, where $T^0$ is the identity map and $B_0=0$. Powers with exponent $0$ are $1$, also for $b=-1$.

For $\gamma\ne0$ the hypothesis says that $\gamma$ is a linear translator with parameter $b$ for $f$. See [Linear translator of a finite-field function](linear-translator.md), and [Fixed points and cycle lengths of a translator permutation](lengths-of-the-cycles.md) for the cycles of $T$ when $K$ and $E$ are finite, $\gamma\ne0$ and $b\ne-1$.

## Proof

For $k=0$ both sides are $x$. For $k=1$, the coefficient is $B_1=1$ by the definition of $T$. For $k\ge 2$, assume the formula for $T^{k-1}(x)$. Apply the translator identity with $u=B_{k-1}f(x)\in K$ to obtain $f(T^{k-1}(x))=f(x)+bB_{k-1}f(x)$. Applying $T$ once more gives the displacement coefficient $B_{k-1}+1+bB_{k-1}=1+(1+b)B_{k-1}$, which is $B_k$: the term $j=0$ of the sum is $1$, and the others are $(1+b)$ times the terms of $B_{k-1}$. See [Closed form of a first-order affine recurrence](../../../../../Algebra/algebraic-identities/first-order-affine-recurrences/eq-pow-mul-add-geom-sum.md) for the general solution. For $b=0$ the sum has $k$ terms equal to $1$. For $b\ne0$, multiplying it by $b=(1+b)-1$ gives $(1+b)^k-1$.

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, equation (2) (pp. 2–3) and Lemma 4, equation (6) (p. 6). Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
