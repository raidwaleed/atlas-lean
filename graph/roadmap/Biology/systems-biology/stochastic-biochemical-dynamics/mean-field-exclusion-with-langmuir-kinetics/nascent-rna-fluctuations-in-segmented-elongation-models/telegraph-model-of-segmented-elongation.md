# The telegraph model with segmented elongation

Let $L \ge 1$ be an integer, the number of segments of the gene, and let the rates $s_b, s_u, r, k, d, d_m$ be nonnegative real numbers. A promoter switches $G_{\mathrm{on}} \to G_{\mathrm{off}}$ at rate $s_b$ and back at rate $s_u$. In the on state it initiates a polymerase on segment $1$ at rate $r$. A polymerase on segment $i$ moves to $i + 1$ at rate $k$ (for $i < L$), detaches at rate $d$, and from segment $L$ terminates at rate $k$, producing a mature RNA $M$ that degrades at rate $d_m$. Polymerases do not interact (low traffic). Let $n_0 \in \{0, 1\}$ be the promoter state, $n_i$ the number of polymerases (equivalently nascent RNAs) on segment $i$, and $n$ the number of mature RNAs.

The reactions are independent and of first order: each happens at its rate for every molecule or promoter state that it uses. So $(n_0, n_1, \dots, n_L, n)$ is a continuous-time Markov chain on $\{0,1\} \times \mathbb{Z}_{\ge 0}^{L+1}$. A stationary law is a probability law on this set that the chain preserves, and stationary means, variances and covariances are those under a stationary law. Results that divide by a rate name the rates that have to be positive.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2, stoichiometry Equation (1), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
