# Croot–Sisask lemma on almost periods of convolutions in a finite abelian group

Let $G$ be a finite abelian group. For $f \colon G \to \mathbb{C}$ and a real number $p \ge 1$ put $\|f\|_p = \bigl( \sum_{x \in G} |f(x)|^p \bigr)^{1/p}$. For a nonempty subset $A \subseteq G$ let $f * \mu_A$ be the function

$$
(f * \mu_A)(x) = \frac{1}{|A|} \sum_{a \in A} f(x - a) .
$$

There is an absolute constant $C$ with the following property. Let $A$ and $S$ be nonempty subsets of $G$, let $K$ be a real number with $|A + S| \le K |A|$, let $p \ge 2$ and $0 < \epsilon \le 1$ be real numbers, and let $f \colon G \to \mathbb{C}$. Then there is a set $T \subseteq S$ with

$$
|T| \ge \frac{|S|}{2 K^{C p/\epsilon^2}}
$$

such that for all $t, t' \in T$ the function $g(x) = (f * \mu_A)(x + t - t')$ satisfies

$$
\| g - f * \mu_A \|_p \le \epsilon \|f\|_p .
$$

The constant $C$ does not depend on $G$, $A$, $S$, $K$, $p$, $\epsilon$ or $f$.

## Expansion

Choose elements $a_1, \dots, a_n$ of $A$ independently and uniformly at random, with $n$ of order $p/\epsilon^2$. For independent random signs $\epsilon_i$ and complex numbers $z_i$ the $L^p$ norm of $\sum_i \epsilon_i z_i$ is at most $\sqrt{2p} \, \bigl( \sum_i |z_i|^2 \bigr)^{1/2}$, by an expansion of an even moment. With a symmetrization, this bounds the moments of a sum of independent random variables, and applied at each point $x$ and summed over $x$ it shows that for at least half of the tuples $(a_1, \dots, a_n)$ in $A^n$ the average of the translates $x \mapsto f(x - a_i)$ is within $\frac{\epsilon}{2} \|f\|_p$ of $f * \mu_A$ in the norm $\|\cdot\|_p$. Call these tuples good. For $s \in S$ the tuples $(a_1 + s, \dots, a_n + s)$ with $(a_1, \dots, a_n)$ good lie in $(A + S)^n$, which has at most $K^n |A|^n$ elements. So some tuple $b$ arises in this way from at least $|S|/(2K^n)$ elements $s$ of $S$, and these form the set $T$. For $s \in T$, the average of the translates of $f$ by the entries of $b$ is within $\frac{\epsilon}{2} \|f\|_p$ of the translate $x \mapsto (f * \mu_A)(x - s)$; the triangle inequality for two elements of $T$ gives the result. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Croot and Sisask for the lemma on almost periods of a convolution in the norm of exponent $p$, compare the statement and the size of the set with it and give the place.

## Depends on

- [Convolution on a finite abelian group](../../Analysis/harmonic-analysis/discrete-fourier-analysis/young-s-convolution-inequality-on-finite-groups/fin-group-conv.md), without a normalizing factor

## Proof depends on

- [Marcinkiewicz-Zygmund inequality](../../Probability/laws-of-large-numbers/moment-inequalities-for-sums/marcinkiewicz-zygmund-inequality.md)
- [Khintchine inequality](../../Probability/concentration-inequalities/khintchine-inequality.md)

## Sources

- E. Croot and O. Sisask, "A probabilistic technique for finding almost-periods of convolutions", *Geometric and Functional Analysis* 20 (2010), 1367–1396 (not read; unverified).
