# XOR lemma for statistical distance

Let $p_0,p_1$ be probability mass functions on a finite measurable space $X$ in which
all singletons are measurable. Fix an integer $k \ge 1$. For $c \in \{0,1\}$, let
$q_c = \mathrm{XOR}_k(p_0,p_1;c)$ be the law on $X^k$ obtained by choosing
$b \in \{0,1\}^k$ uniformly subject to $b_1 \oplus \cdots \oplus b_k = c$ and,
conditional on $b$, drawing the coordinates independently with $x_i \sim p_{b_i}$.

Write $\delta(p,q) = \sup_B |p(B)-q(B)|$ for the total variation distance between
the induced probability measures, with $B$ ranging over measurable sets and $X^k$
carrying the product $\sigma$-algebra. Then

$$
\delta(q_0,q_1) = \delta(p_0,p_1)^k.
$$

## Proof sketch

Writing $\delta=\delta(p_0,p_1)$ and expanding the parity-restricted averages as $\frac{1}{2^{k}}\sum_b (1 \pm (-1)^{\oplus b})\prod_i p_{b_i}(x_i)$, the difference of the two masses is $2^{-(k-1)}\sum_b (-1)^{\oplus b}\prod_i p_{b_i}(x_i) = 2^{-(k-1)}\prod_i (p_0(x_i) - p_1(x_i))$. Summing absolute values over $x$ factors over coordinates into $2^{-(k-1)}(2\delta)^k$, and halving gives $\delta^k$.

## Sources

- A. Sahai and S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", Journal of the ACM 50(2), 2003.
