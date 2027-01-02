# The failures-divergences model of CSP

Let $\Sigma$ be any alphabet of ordinary events. Adjoin a distinct termination signal $\checkmark$ to obtain $E=\Sigma\cup\{\checkmark\}$. An *admissible* word is a finite word over $\Sigma$, possibly empty, with an optional final $\checkmark$. Write $W=\Sigma^{*\checkmark}$ for the set of admissible words, $st$ for concatenation and $\langle a\rangle$ for a one-letter word.

For a pair $P=(F,D)$ of a failure relation $F\subseteq E^*\times\mathcal P(E)$ and a divergence set $D\subseteq E^*$, read the traces off from the failures:

$$
\mathrm{traces}_\bot(P)=\{s\in E^*\mid \exists X\subseteq E,\ (s,X)\in F\}.
$$

The pair belongs to the *failures-divergences model* $\mathcal N$ exactly when the following conditions hold. Here $s,t$ range over $E^*$ and $X,Y$ over subsets of $E$ that need not be finite and may contain $\checkmark$.

- F1: $\mathrm{traces}_\bot(P)$ is a nonempty, prefix-closed subset of $W$.
- F2: If $(s,X)\in F$ and $Y\subseteq X$, then $(s,Y)\in F$.
- F3: If $(s,X)\in F$ and $s\langle a\rangle\notin\mathrm{traces}_\bot(P)$ for every $a\in Y$, then $(s,X\cup Y)\in F$.
- F4: If $s\langle\checkmark\rangle\in\mathrm{traces}_\bot(P)$, then $(s,\Sigma)\in F$.
- D1: If $s\in D\cap\Sigma^*$ and $t\in W$, then $st\in D$.
- D2: If $s\in D$, then $(s,X)\in F$ for every $X\subseteq E$.
- D3: If $s\langle\checkmark\rangle\in D$, then $s\in D$.

In particular, every divergent word is admissible: take $X=\varnothing$ in D2 and use F1.

See also the [failures-divergences denotation of a state](failures-divergences-denotation-of-a-state.md) and the [least element of this model](least-element-of-the-failures-divergences-model.md).

## Remarks

The source's claims beyond the statement above.

The refinement order is separate from the conditions on a pair. For $(F,D),(F',D')\in\mathcal N$, `Cslib.LTS.CSPFailuresDivergences.le_iff` gives

$$
(F,D)\sqsubseteq_{FD}(F',D')\quad\Longleftrightarrow\quad F'\subseteq F\ \land\ D'\subseteq D.
$$

## Sources

- A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997; revised edition 2005, author's online version, <https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf>, Section 8.3.1 ("Building the model"): the healthiness conditions F1–F4 and D1–D3, the refinement order $\sqsubseteq_{FD}$ and the element $\bot_{\mathcal{N}}$.
