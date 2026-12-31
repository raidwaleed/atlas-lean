# Combining storage blocks with time-varying spill caps

A block of inflows and withdrawals can be summarised by two volumes even if the
spill limit changes at every step. The first is the total net input. The second
is the most that can remain at the end, allowing any starting balance.

Let $n\ge 1$ be an integer. At each step $0\le i<n$, let $a_i\in\mathbb R$ be
inflow minus withdrawal and let $b_i\ge 0$ be the real spill cap applied **after**
that net input. All volumes use the same unit. The step sends a real balance $s$
to $\min\{s+a_i,b_i\}$; a negative result is carried forward, not replaced by zero.
Write $T_{p,q}$ for the map obtained by applying steps $p,\ldots,q-1$ in that
order, for integers $0\le p\le q\le n$. The empty block acts as the identity.

Write $A_{p,q}=\sum_{i=p}^{q-1}a_i$, with $A_{q,q}=0$. For $p<q$ define the
effective cap

$$
B_{p,q}=\min_{p\le j<q}\bigl(b_j+A_{j+1,q}\bigr).
$$

**Block composition law.** For every nonempty block and every $s\in\mathbb R$,

$$
T_{p,q}(s)=\min\{s+A_{p,q},B_{p,q}\}.
$$

For $0\le p<q<r\le n$, the summaries of adjacent blocks combine in time order by

$$
(A_{p,r},B_{p,r})=
\bigl(A_{p,q}+A_{q,r},\ \min\{B_{p,q}+A_{q,r},B_{q,r}\}\bigr).
$$

The summary does not depend on how the blocks are grouped, provided they stay
in chronological order. No periodicity or feasibility assumption is imposed.

## Depends on

- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md), for the net input over a block and over each tail after a spill.

## Proof depends on

- [Sum over the empty range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-zero.md), for the tail after the last step.
- [Last term of a sum over a range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md), to extend each net input by one step.

## Expansion

Separate the update of the effective cap on appending a single step from the
combination of two nonempty blocks. Treat the empty block separately, since
there is no finite cap for the identity map on all real balances.

## Sources

- The variable-cap block formula and composition law are derived here.
  `EarthScience.storage_eq_capacity_sub_requiredStorageAt` in
  `PhyslibExt.EarthScience.StorageCapacity` supplies the convention of spilling
  after withdrawal and retaining negative balances; its own statement concerns
  a fixed capacity and a full start.
