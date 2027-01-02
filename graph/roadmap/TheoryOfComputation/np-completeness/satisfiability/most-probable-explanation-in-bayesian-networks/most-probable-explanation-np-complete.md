# MOST PROBABLE EXPLANATION in Bayesian networks is NP-complete

The decision problem [MOST PROBABLE EXPLANATION in Bayesian networks](most-probable-explanation-dec.md) is NP-complete: it belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: an integer $d \ge 1$; a Bayesian network on variables $X_0, \dots, X_{n-1}$ ($n \ge 0$) with values in $\{0, \dots, d-1\}$, the parents of $X_k$ being distinct variables $X_j$ with $j < k$, with, for each value combination $u$ of the parents, rationals $\theta_{x|u} \in [0, 1]$ summing to 1 over $x$; evidence $e$ fixing values of distinct variables; and a rational $p$ of any sign, numbers in binary. Question: is there an assignment $x$ of all variables agreeing with $e$ with $\prod_k \theta_{x_k | x_{\mathrm{pa}(k)}} > p$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP](most-probable-explanation-mem-np.md), and [SAT reduces to MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks](sat-dec-poly-many-one-red-most-probable.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Shimony (1994); Park and Darwiche (2004).
