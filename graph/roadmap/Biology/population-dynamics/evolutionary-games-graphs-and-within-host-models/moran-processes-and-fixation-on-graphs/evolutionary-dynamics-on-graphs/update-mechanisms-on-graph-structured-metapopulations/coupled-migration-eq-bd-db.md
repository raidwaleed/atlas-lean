# Coupled-migration updates are Bd, Db or neutral on the weighted graph of individuals

**Coupled-migration updates are Bd, Db or neutral on the weighted graph of
individuals** (Yagoobi, Sharma and Traulsen 2023). Patches carry
well-mixed subpopulations of fixed sizes `Nᵢ` with `nᵢ` mutants, connected by
`w i j ≥ 0` with `w i i = 0`; `N = ∑ i, Nᵢ` and `n = ∑ i, nᵢ`. Mutants have birth
parameter `r` and death parameter `t`. Each birth-first step (MBBdd/Mbbdd) chooses
patch `i` with its collective birth parameter `r * nᵢ + (Nᵢ - nᵢ)` over the total
(uniformly over individuals when neutral), then an individual of it with its birth
parameter; each death-first step (MDDbb/Mddbb) chooses patch `i` with its collective
death parameter `t * nᵢ + (Nᵢ - nᵢ)` over the total (uniformly over individuals when
neutral), then an individual to die with its death parameter. With `1 - λ` the
offspring stays in (birth-first) or comes from (death-first) a uniform individual of
patch `i`; with `λ` it migrates to/from `j` with `w i j * Nⱼ / ∑ k, w i k * Nₖ` and
a uniform individual there. Birth-first updating is Bd updating and death-first
updating is Db updating on the `N` individuals with the weights of `metapopWeight`,
which sum to `1` over all recipients; with neutral first-event parameters (`r = 1`,
`t = 1`) these are the completely neutral models. Finiteness, positive patch sizes,
`0 ≤ λ ≤ 1`, `0 < r`, `0 < t` and positive migration denominators are assumptions of
this formalization.

## Sources

- S. Yagoobi, N. Sharma and A. Traulsen, *Categorizing update mechanisms for graph-structured metapopulations*, J. R. Soc. Interface 20 (2023) 20220769, Appendix C, https://doi.org/10.1098/rsif.2022.0769, for the birth-first weights (MBBdd as Bd updating). The source only lists the other equivalences: MDDbb with Db updating, and Mbbdd and Mddbb with the completely neutral models.
