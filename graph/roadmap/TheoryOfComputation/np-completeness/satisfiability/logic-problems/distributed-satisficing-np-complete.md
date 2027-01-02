# DISTRIBUTED SATISFICING is NP-complete

The decision problem [DISTRIBUTED SATISFICING](distributed-satisficing-dec.md) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: finite sets $Y_I = \{0, \dots, a-1\}$, $Y_{II} = \{0, \dots, b-1\}$ of observations and $U_I = \{0, \dots, c-1\}$, $U_{II} = \{0, \dots, d-1\}$ of decisions ($a, b, c, d \ge 0$, any may be empty), and a finite list of allowed quadruples $(y_I, y_{II}, u_I, u_{II})$ in $Y_I \times Y_{II} \times U_I \times U_{II}$. Question: are there maps $\gamma_I : Y_I \to U_I$ and $\gamma_{II} : Y_{II} \to U_{II}$ such that $(y_I, y_{II}, \gamma_I(y_I), \gamma_{II}(y_{II}))$ is allowed for all $y_I \in Y_I$ and $y_{II} \in Y_{II}$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP](distributed-satisficing-mem-np.md), and [SAT reduces to ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN](sat-dec-poly-many-one-red-distributed-sa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- C. H. Papadimitriou and J. Tsitsiklis, "On the complexity of designing distributed protocols", Information and Control 53 (1982), 211-218, doi:10.1016/S0019-9958(82)91034-8, Section 2 (DISTRIBUTED SATISFICING) and Theorem 1.
