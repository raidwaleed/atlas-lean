# Inductive sequence interpolants for infeasible paths

Let $\mathcal{T}$ be a theory in a first-order language, that is, a set of sentences, let $X$ be a set of state variables, and let $x_0, x_1, \dots, x_n$ ($n \ge 1$) be pairwise disjoint renamed copies of $X$, for the steps $0, 1, \dots, n$. Let $\phi_0$ and $\psi_{\mathrm{err}}$ be formulas of the language with free variables in $X$, the initial condition and the error condition, and let $\rho_1, \dots, \rho_n$ be formulas with free variables in two disjoint copies of $X$, the transitions. The *path formula* is

$$
\phi_0(x_0) \land \bigwedge_{i=1}^n \rho_i(x_{i-1}, x_i) \land \psi_{\mathrm{err}}(x_n).
$$

For formulas $A$ and $B$ with free variables in $x_0, \dots, x_n$, write $A \models_{\mathcal{T}} B$ if in every nonempty model of $\mathcal{T}$ every assignment of the variables that satisfies $A$ satisfies $B$.

An *inductive sequence interpolant* (or *path interpolant*) for $(\phi_0, \rho_1, \dots, \rho_n, \psi_{\mathrm{err}})$ is a tuple $(\hat\phi_0, \hat\phi_1, \dots, \hat\phi_n)$ of formulas of the language, with free variables in $x_0, \dots, x_n$, satisfying:

1. **Initiation:** $\phi_0(x_0) \models_{\mathcal{T}} \hat\phi_0$;
2. **Step inductiveness:** for every $i \in \{1, \dots, n\}$, $\hat\phi_{i-1} \land \rho_i(x_{i-1}, x_i) \models_{\mathcal{T}} \hat\phi_i$;
3. **Error refutation:** $\hat\phi_n \land \psi_{\mathrm{err}}(x_n) \models_{\mathcal{T}} \bot$;
4. **Shared vocabulary:** for every $i \in \{0, \dots, n\}$, every function symbol, relation symbol and free variable that occurs in $\hat\phi_i$ occurs both in at least one of the formulas $\phi_0(x_0), \rho_1(x_0, x_1), \dots, \rho_i(x_{i-1}, x_i)$ (only $\phi_0(x_0)$ for $i = 0$) and in at least one of the formulas $\rho_{i+1}(x_i, x_{i+1}), \dots, \rho_n(x_{n-1}, x_n), \psi_{\mathrm{err}}(x_n)$ (only $\psi_{\mathrm{err}}(x_n)$ for $i = n$). Constants count as function symbols, and the equality sign is not counted.

In particular, the free variables of $\hat\phi_i$ lie in $x_i$, by condition 4, and no assignment in a nonempty model of $\mathcal{T}$ satisfies the path formula, by conditions 1 to 3.

See [Craig interpolation for first-order logic](../../../../Logic/proof-theory/craig-interpolation-for-first-order-logic.md) and [Craig interpolation, semantic form](../../../../Logic/propositional-logic/craig-interpolation/exists-interpolant.md) for interpolation between two formulas.

By conditions 1 and 2 the formulas $\hat\phi_i$ over-approximate the states along the trace: for every $i \in \{0, \dots, n\}$, in every nonempty model of $\mathcal{T}$ every assignment that satisfies $\phi_0(x_0) \land \rho_1(x_0, x_1) \land \dots \land \rho_i(x_{i-1}, x_i)$ satisfies $\hat\phi_i$. This is not part of the definition.

The path is *infeasible* if its path formula is unsatisfiable modulo $\mathcal{T}$. Propositional logic and quantifier-free equality with uninterpreted functions enjoy Craig interpolation, and so does quantifier-free linear rational arithmetic if the symbols of arithmetic may occur in every interpolant. This is not part of the definition.

## Sources

- T. A. Henzinger, R. Jhala, R. Majumdar, and K. L. McMillan, "Abstractions from proofs", *Proceedings of the 31st ACM POPL*, 2004, pp. 232–244, Sections 2–3, <https://doi.org/10.1145/964001.964021>
- R. Jhala and K. L. McMillan, "A practical and complete approach to predicate refinement", *TACAS 2006*, LNCS 3920, Springer, 2006, pp. 459–473, Section 2, <https://doi.org/10.1007/11691372_33>
- K. L. McMillan, "Lazy abstraction with interpolants", *CAV 2006*, LNCS 4144, Springer, 2006, pp. 123–136, Section 2, <https://doi.org/10.1007/11817963_14>
