# One step of a Turing machine is a local rule on the folded tape

Let $Q$ and $\Gamma$ be finite sets, let $\sqcup\in\Gamma$ be the blank, and let $\delta$ be a partial map from $Q\times\Gamma$ to $Q\times\Gamma\times\{-1,0,1\}$. A configuration is a triple $C=(q,h,T)$ of a state $q$, a head position $h\in\mathbb Z$ and a tape $T:\mathbb Z\to\Gamma$. Its successor $C'$ is $C$ itself if $\delta(q,T(h))$ is undefined; if $\delta(q,T(h))=(q',b,m)$, then $C'=(q',h+m,T')$, where $T'$ agrees with $T$ except that $T'(h)=b$.

The *folded* configuration of $C$ is the sequence $F(C)=(F_p)_{p\ge0}$ over the finite set $\Delta=\Gamma\times\Gamma\times\bigl(\{\mathrm{none}\}\cup Q\times\{\mathrm{up},\mathrm{down}\}\bigr)$ with

$$
F_p=\bigl(T(p),\,T(-p-1),\,\mu_p\bigr),\qquad
\mu_p=\begin{cases}(q,\mathrm{up})&h=p,\\(q,\mathrm{down})&h=-p-1,\\\mathrm{none}&\text{otherwise.}\end{cases}
$$

There is a map $u:(\Delta\cup\{\bot\})\times\Delta\times\Delta\to\Delta$, computable from $Q$, $\Gamma$ and $\delta$, such that for every configuration $C$ and every $p\ge0$

$$
F(C')_p=u\bigl(F(C)_{p-1},\,F(C)_p,\,F(C)_{p+1}\bigr),\qquad F(C)_{-1}:=\bot .
$$

The map $u$ is defined on all triples. Those in which more than one entry has a third component different from $\mathrm{none}$ do not occur in a folded configuration; on them $u$ returns the middle entry.

## Depends on

- [Halting of a single-tape machine](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md), for single-tape machines

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
