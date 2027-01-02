# The stable failures model of CSP

Let $\Sigma$ be any alphabet of ordinary events and $\checkmark$ a termination signal not in $\Sigma$. Put $E=\Sigma\cup\{\checkmark\}$. A word is *admissible* if it consists of a finite sequence of ordinary events, possibly empty, optionally followed by $\checkmark$. Denote the set of these words by $W=\Sigma^{*\checkmark}$ and write $s\langle a\rangle$ for the word obtained by appending $a$ to $s$.

The *stable failures model* $\mathcal F$ consists of pairs $(T,F)$ of a trace set $T\subseteq E^*$ and a failure relation $F\subseteq E^*\times\mathcal P(E)$ satisfying the conditions below. Here $s$ ranges over $E^*$ and $X,Y$ over subsets of $E$. Refusal sets need not be finite and may contain the termination signal.

- T1: $T$ is a nonempty, prefix-closed subset of $W$.
- T2: If $(s,X)\in F$, then $s\in T$.
- F2: If $(s,X)\in F$ and $Y\subseteq X$, then $(s,Y)\in F$.
- F3: If $(s,X)\in F$ and $s\langle a\rangle\notin T$ for every $a\in Y$, then $(s,X\cup Y)\in F$.
- F4: If $s\langle\checkmark\rangle\in T$, then $(s,\Sigma)\in F$.
- T3: If $s\langle\checkmark\rangle\in T$, then $(s\langle\checkmark\rangle,X)\in F$ for every $X\subseteq E$.

See also the [stable failures denotation of a state](stable-failures-denotation-of-a-state.md).

## Remarks

The source's claims beyond the statement above.

The refinement order is separate from the conditions on a pair. For $(T,F),(T',F')\in\mathcal F$, `Cslib.LTS.CSPStableFailures.le_iff` gives

$$
(T,F)\sqsubseteq_F(T',F')\quad\Longleftrightarrow\quad T'\subseteq T\ \land\ F'\subseteq F.
$$

## Sources

- A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997; revised edition 2005, author's online version, <https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf>, Section 8.4 ("The stable failures model"): the healthiness conditions T1, T2, F2–F4 and T3 and the refinement order $\sqsubseteq_F$; conditions F2–F4 are those of Section 8.3.1 with $T$ in place of $\mathrm{traces}_\bot(P)$.
