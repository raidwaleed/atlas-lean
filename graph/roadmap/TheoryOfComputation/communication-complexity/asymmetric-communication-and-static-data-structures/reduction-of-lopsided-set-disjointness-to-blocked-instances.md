# Reduction of lopsided set disjointness to blocked instances

The problems $\mathrm{LSD}_{N,B}$ and blocked $\mathrm{LSD}_{N,B}$ are those of [lopsided set disjointness](lopsided-set-disjointness.md) and [blocked lopsided set disjointness](blocked-lopsided-set-disjointness.md). Protocols and $[a,b]$-protocols are meant as in [Deterministic $[a, b]$-protocol](asymmetric-protocol.md).

**Theorem.** Let $N, B \ge 1$ and $a, b \ge 0$ be integers.

1. If there is a deterministic $[a, b]$-protocol that computes blocked $\mathrm{LSD}_{N,B}$, then there is a deterministic $[a + 2N - 1, b]$-protocol that computes $\mathrm{LSD}_{N,B}$.
2. Let $0 \le \varepsilon \le 1$. If there is a public-coin $[a, b]$-protocol that gives the value of blocked $\mathrm{LSD}_{N,B}$ on every input with error probability at most $\varepsilon$, then there is a public-coin $[a + 2N - 1, b]$-protocol that does so for $\mathrm{LSD}_{N,B}$.

So $\mathrm{LSD}_{N,B}$ reduces to its blocked restriction with $O(N)$ additional bits, all sent by Alice.

## Proof sketch

Alice first sends the numbers $n_i$ of elements of $S$ in the blocks $\{i\} \times [B]$. Then both parties replace the block $\{i\} \times [B]$ by $n_i$ copies of it, which gives $N$ blocks in all. Alice puts the $n_i$ elements of $S$ in this block into its $n_i$ copies, one into each, and Bob puts his part of the block into every copy.

## Depends on

- [Lopsided set disjointness](lopsided-set-disjointness.md)
- [Blocked lopsided set disjointness](blocked-lopsided-set-disjointness.md)
- [Deterministic $[a, b]$-protocol](asymmetric-protocol.md)
- [Randomized protocol](../randomized-and-distributional-communication/randomized-communication-protocols/randomized-protocol.md): public-coin protocols as distributions on deterministic protocols.

## Proof depends on

None.

## Expansion

- A good expansion compares the statement with Lemma 9 of the source (not read; unverified), which gives $O(N)$ additional communication, and states the theorem above in Lean.

## Sources

- Mihai Pătraşcu, "Unifying the Landscape of Cell-Probe Lower Bounds", SIAM Journal on Computing 40(3) (2011); FOCS (2008), arXiv:1010.3783, Lemma 9 (not read; unverified). The constant $2N - 1$ and the proof are derived here.
