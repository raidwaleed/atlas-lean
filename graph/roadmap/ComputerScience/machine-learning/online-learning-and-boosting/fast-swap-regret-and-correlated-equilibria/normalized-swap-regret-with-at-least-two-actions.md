# Lower bounds for normalized swap regret with at least two actions

Let $N,T\ge1$ be integers. The learner, the oblivious adversary and the cumulative distributional swap regret $\mathrm{Reg}_T$ are those of [Lower bounds for swap regret against an oblivious adversary](swap-regret-exponential-lower-bound.md). The constants $c,c'>0$ are those of its part 1, and the numbers $\delta_N$ those of its part 2. The normalized swap regret is $\mathrm{Reg}_T/T$. A learner achieves **$\varepsilon$-swap regret** after $T$ rounds if $\mathbb E[\mathrm{Reg}_T]/T\le\varepsilon$ against every adaptive adversary, in particular against every oblivious one. Logarithms are natural.

**Theorem.** Assume $N\ge2$.

1. There is an oblivious adversary that forces on every learner

    $$
    \frac{\mathbb E[\mathrm{Reg}_T]}{T}\ge\min\Big\{\frac12,\;\Big(\frac{c'}{\log(T/c)}\Big)^{6},\;\frac{\sqrt{cN/T}}{(\log N)^{6}}\Big\},
    $$

    where the second term is left out if $T\le c$. So a normalized swap regret of $\tilde\Omega\big(\min(1,\sqrt{N/T})\big)$ is unavoidable, where $\tilde\Omega$ leaves out powers of $1+\log N$ and $1+\log T$.

2. Let $0<\varepsilon<\frac12$. A learner that achieves $\varepsilon$-swap regret after $T$ rounds has

    $$
    T>c\cdot\min\Big\{\exp\big(c'(2\varepsilon)^{-1/6}\big),\;\frac{N}{4(\log N)^{12}\,\varepsilon^2}\Big\}.
    $$

    So the number of rounds must be exponential in a power of $1/\varepsilon$, at least $\exp(\Omega(\varepsilon^{-1/6}))$ as $\varepsilon\to0$, unless it is more than $cN/(4(\log N)^{12}\varepsilon^2)$, which is nearly linear in $N$.

3. There is an absolute constant $C_0>0$ such that, for $T\ge2$, there is an oblivious adversary that forces on every learner

    $$
    \mathbb E[\mathrm{Reg}_T]\ge C_0\min\Big\{\frac{T}{\log T},\;\sqrt{N^{1-\delta_N}\,T}\Big\}.
    $$

The case $N=1$ is left out: there every swap regret is $0$, the bounds in parts 1 and 2 divide by $\log N=0$, and the bound in part 3 is false.

The statement is derived here from the two parts of the linked page.

## Depends on

- [Lower bounds for swap regret against an oblivious adversary](swap-regret-exponential-lower-bound.md)

## Proof depends on

- [Lower bounds for swap regret against an oblivious adversary](swap-regret-exponential-lower-bound.md)

## Proof sketch

(derived here from the prerequisites; not the source's proof)

*Part 1.* The right-hand side, taken as $\varepsilon$, lies in $(0,1)$ and satisfies the condition of part 1 of the linked page: its second term gives $T\le c\exp(c'\varepsilon^{-1/6})$, which also holds if $T\le c$, and its third term gives $T\le cN/((\log N)^{12}\varepsilon^2)$. Rearranging both horizon inequalities shows that this minimum is the largest allowed $\varepsilon\le\frac12$. It is at most a constant times $\min(1,\sqrt{N/T})$, and at least that quantity divided by polylogarithmic factors in $N$ and $T$.

*Part 2.* Otherwise part 1 of the linked page, with $2\varepsilon$ in place of $\varepsilon$, gives an adversary that forces at least $2\varepsilon>\varepsilon$.

*Part 3.* For all $N$ and $T$ above the two thresholds this is part 2 of the linked page. In the remaining cases $N$ or $T$ is bounded, so the minimum is at most a constant times $\sqrt T$. There the adversary rewards one of two fixed actions, chosen by an independent fair coin in each round, with $1$ and all other actions with $0$. Every learner earns at most $T/2$ in expectation, and the better of the two actions earns $T/2+\mathbb E|S_T|/2$, where $S_T$ is a sum of $T$ independent signs and $\mathbb E|S_T|=\Omega(\sqrt T)$. Maps $\phi$ with a single value show that the swap regret is at least the regret against the better action.

## Expansion

- Compare the three parts with the forms in the sources below, and record where each of them is stated there.

## Sources

- Y. Dagan, C. Daskalakis, M. Fishelson, N. Golowich, "From External to Swap Regret 2.0: An Efficient Reduction for Large Action Spaces", STOC (2024), arXiv:2310.19786, Corollary 4.2 and Theorem 1.7.
- B. Peng, A. Rubinstein, "Fast Swap Regret Minimization and Applications to Approximate Correlated Equilibria", STOC (2024), arXiv:2310.19647, Theorem 1.2.
