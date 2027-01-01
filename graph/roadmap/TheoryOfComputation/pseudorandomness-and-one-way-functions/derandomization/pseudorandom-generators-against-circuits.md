# Pseudorandom generators against circuits

A *Boolean circuit* with $n$ inputs is a finite sequence of [gates](../../complexity-classes/time-and-space-complexity-classes/acgate.md), each of which is an input variable, a constant, the negation of an earlier gate, or the conjunction or disjunction of a list of at most two earlier gates. The empty conjunction is $1$ and the empty disjunction is $0$. The *size* of the circuit is its number of gates, where input variables and constants count as gates. For $x \in \{0,1\}^n$ let $C(x)$ be the [value](../../complexity-classes/time-and-space-complexity-classes/circuit-eval.md) of the last gate of $C$, and $C(x) = 0$ if $C$ has no gate.

Let $\ell : \mathbb{N} \to \mathbb{N}$ and $s, \varepsilon : \mathbb{N} \to \mathbb{R}$. A family of functions $G_n : \{0,1\}^{\ell(n)} \to \{0,1\}^{n}$, $n \in \mathbb{N}$, is an *$(s, \varepsilon)$-pseudorandom generator* if $\ell(n) < n$ for every $n \ge 1$ and if for every $n$ and every Boolean circuit $C$ with $n$ inputs and size at most $s(n)$,

$$\bigl|\Pr[C(G_n(U_{\ell(n)})) = 1] - \Pr[C(U_n) = 1]\bigr| \le \varepsilon(n),$$

where $U_k$ is uniform on $\{0,1\}^k$. The number $\ell(0)$ is arbitrary. For $n = 0$ the left-hand side is $0$, since $\{0,1\}^0$ has one element.

See also [Polynomial time with polynomial advice](../../complexity-classes/time-and-space-complexity-classes/ppoly.md).

## Remarks

The source's claims beyond the statement above. For derandomization one further requires that $G_n$ be [computable in time $2^{O(\ell(n))}$](computability-in-time-exponential-in-the-seed-length.md).

## Sources

- S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7(1–3), 2012, <https://people.seas.harvard.edu/~salil/pseudorandomness/>
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009
