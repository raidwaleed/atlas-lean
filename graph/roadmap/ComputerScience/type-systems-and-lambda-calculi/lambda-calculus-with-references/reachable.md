# Configurations on the evaluation path of Landin's knot

Fix any type $B$ of base types in the simply typed lambda calculus with references.
Let $K$ be [Landin's knot](knot.md) over $B$ and $\ell_0$ the store location $0$.
Write $[\,]$ for the empty store and, for any term $t$, $[t]$ for the store with the
single entry $t$ at $\ell_0$.

Let $\iota = \lambda x{:}\mathrm{Unit}.\,x$ and $b_0 = \lambda x{:}\mathrm{Unit}.\,(!\ell_0)\,x$.
Set $a = (!\ell_0)\ \mathrm{unit}$ and $b = b_0\ \mathrm{unit}$.
Let $c_1$ be $K$ with its argument $\mathrm{ref}\ \iota$ replaced by $\ell_0$, and set
$c_2 = (\lambda y{:}\mathrm{Unit}.\,a)\,(\ell_0 := b_0)$ and
$c_3 = (\lambda y{:}\mathrm{Unit}.\,a)\ \mathrm{unit}$.

Define the list $L$ of configurations (term, store) by

$$
L = \bigl[(K, [\,]), (c_1, [\iota]), (c_2, [\iota]), (c_3, [b_0]), (a, [b_0]), (b, [b_0])\bigr].
$$

For the individual transitions, see [the first four steps of Landin's knot](knot-prefix.md)
and [the cycle of Landin's knot](knot-cycle.md).
See also [reachability and list membership for Landin's knot](mem-reachable-of-steps.md).
