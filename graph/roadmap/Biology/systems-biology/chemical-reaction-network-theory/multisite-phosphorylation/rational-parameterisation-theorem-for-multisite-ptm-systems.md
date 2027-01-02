# Rational parameterisation of multisite modification steady states

For a multisite post-translational modification system of the class considered by Thomson and Gunawardena (2009) — a substrate with several modification sites, $L$ enzymes acting by mechanisms built from binding, unbinding and catalysis, with mass-action kinetics and positive rate constants, satisfying the source's two strong-connectivity conditions (Condition 1: for each enzyme sub-network $T$, the labelled graph $G_T$ on its enzyme–substrate complexes and free enzyme is strongly connected; Condition 2 in the case the source treats: the labelled graph $G_S$ on the modforms is strongly connected (Section 3.4)) — the steady-state concentrations of the modforms (substrate modification states), taken up to scale, have a rational parameterisation: there are rational functions of the $L$ free enzyme concentrations, well defined where the maximal minor $\rho_1$ does not vanish, that map onto the modform ratios of the steady states with $\rho_1 \ne 0$. These ratios are a part of the projectivized steady-state set $\pi(V)_{\mathbb P}$ of modform concentrations, a projective set that may need completing to a variety (their Theorem 4). Steady states with $\rho_1 = 0$ are not covered: with at least two modforms and no enzyme, free or bound, every vector of modform concentrations is steady.

## Depends on

- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Reaction networks for multisite post-translational modification](multisite-ptm-reaction-network.md)
- [Eliminating the complexes of a modification subnetwork](ptm-enzyme-complex-elimination.md)
- [Solving reduced modform balances by tree-weight ratios](ptm-modform-balance-elimination.md)

## Proof depends on

- [Markov chain tree theorem](../../stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)

## Expansion

1. Define the projection of the real mass-action steady-state locus onto the modform coordinates and its projectivization by nonzero real scaling. Distinguish this projective set from its algebraic completion (§3.6).
2. Record the subnetwork flux identity (14) and its steady-state consequence (Lemma 3): each subnetwork has zero net free-enzyme flux even when it shares its enzyme with other subnetworks. The linked elimination results give the two Laplacian systems.
3. Combine the elimination steps into the full steady-state reconstruction of Theorem 2, including its converse on $\rho_1\ne 0$. State the projective parameterization for the projection of steady states on that locus. For $N\ge 2$ this is not the unrestricted projection in §3.6: taking all free enzymes and complexes to be zero makes every modform vector steady, including nonzero vectors with $s_1=0$, whereas the ratio map has first projective coordinate $1$.
4. Keep growth in the number of stable steady states as a separate result, and prove stability there under explicit hypotheses on the rate constants and the total amounts. The work on unlimited multistability that the source cites for it counts up to $\lfloor (n + 2)/2 \rfloor$ stable states for $n$ sites. Its main text constructs $n + 1$ steady states for even $n$, and $n$ for odd $n$. The count of stable ones rests on the observation that unstable and stable states alternate when they are ordered by the ratio of free kinase to free phosphatase; the main text gives no proof of this and refers to the supplement (not read here). The [existing futile-cycle lower bound](at-least-n-1-or-n-steady-states-in-the-n-site-futile-cycle.md) counts positive steady states and does not assert their stability.

## Sources

- M. Thomson and J. Gunawardena, The rational parameterisation theorem for multisite post-translational modification systems, J. Theor. Biol. 261 (2009), 626–636, Theorem 4. <https://doi.org/10.1016/j.jtbi.2009.09.003> For the separate question of stability, §4 of this paper points to the work on multistability listed next, its reference [41].
- M. Thomson and J. Gunawardena, "Unlimited multistability in multisite phosphorylation systems", Nature 460 (2009), 274–277, <https://doi.org/10.1038/nature08102>: the steady states constructed from the zeros of a polynomial, and the alternation of stable and unstable states; read in the [author manuscript](https://pmc.ncbi.nlm.nih.gov/articles/PMC2859978/), without the supplement.
