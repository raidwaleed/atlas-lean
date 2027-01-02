# Joint typicality (finite iid)

Let $(X_i, Y_i)$ be i.i.d. with law $P_{XY}$ on finite alphabets and $\varepsilon > 0$. For $n \ge 1$ the jointly typical set
$A_\varepsilon^{(n)}$ consists of the pairs $(x^n, y^n)$ with $\lvert -\frac1n \log P_X(x^n) - H(X) \rvert \le \varepsilon$,
$\lvert -\frac1n \log P_Y(y^n) - H(Y) \rvert \le \varepsilon$ and $\lvert -\frac1n \log P_{XY}(x^n, y^n) - H(X,Y) \rvert \le \varepsilon$
(all probabilities positive; logarithms to base 2, [entropies](../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
and the [mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md) $I(X;Y)$ in bits). Then:

1. $\Pr[(X^n, Y^n) \in A_\varepsilon^{(n)}] \to 1$ as $n \to \infty$;
2. $\lvert A_\varepsilon^{(n)} \rvert \le 2^{n(H(X,Y) + \varepsilon)}$ for every $n \ge 1$;
3. if $X'^n \sim P_X^n$ and $Y'^n \sim P_Y^n$ are independent, then
   $\Pr[(X'^n, Y'^n) \in A_\varepsilon^{(n)}] \le 2^{-n(I(X;Y) - 3\varepsilon)}$ for every $n \ge 1$.

## Proof sketch

1. By the [AEP](remaining-clauses-of-aep-and-typical-sets.md), applied to the laws $P_X$, $P_Y$ and $P_{XY}$, each of the three
   conditions holds with probability tending to $1$. So all three hold together with probability tending to $1$.
2. Each pair in $A_\varepsilon^{(n)}$ has $P_{XY}(x^n, y^n) \ge 2^{-n(H(X,Y) + \varepsilon)}$, and these probabilities add up to at most $1$.
3. Each pair in $A_\varepsilon^{(n)}$ has $P_X(x^n) \le 2^{-n(H(X) - \varepsilon)}$ and $P_Y(y^n) \le 2^{-n(H(Y) - \varepsilon)}$. With part 2 the
   probability is at most $2^{n(H(X,Y) + \varepsilon)}\, 2^{-n(H(X) - \varepsilon)}\, 2^{-n(H(Y) - \varepsilon)}$, and
   $I(X;Y) = H(X) + H(Y) - H(X,Y)$.

## Sources

- M. M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8 (2019), Section 14.5: Definition 14.5.3 and
  Properties 14.5.1, 14.5.2, (14.35), and 14.5.4, (14.39). <https://arxiv.org/pdf/1106.1445v8.pdf>
