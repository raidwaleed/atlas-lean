# Evaluation in the ML fragment with integer references

Let $V$ be a set of value identifiers and consider the [expressions of the ML fragment](an-ml-fragment-with-integer-references.md) over $V$. A *state* $s$ is a finite map from
the set $\mathbb{N}$ of locations to the integers; its *domain* $\mathrm{dom}(s)$ is the finite set of locations at which it is defined. Write $s[\ell \mapsto n]$ for the state that maps $\ell$ to $n$ and agrees with $s$ at every
other location, whether or not $\ell \in \mathrm{dom}(s)$. Write $e[v/x]$ for the expression $e$ with the free occurrences of $x$ replaced by $v$; no bound identifier is renamed.

The *evaluation relation* $s, e \Rightarrow v, s'$, between a state $s$, an expression $e$, an expression $v$ and a state $s'$, is defined inductively by these rules:

- $s, v \Rightarrow v, s$ for every [closed canonical form](closed-canonical-forms-of-the-ml-fragment-with-integer-references.md) $v$;
- $s, \mathrm{if}\ e_1\ \mathrm{then}\ e_2\ \mathrm{else}\ e_3 \Rightarrow v, s_2$ when $s, e_1 \Rightarrow \mathrm{true}, s_1$ and $s_1, e_2 \Rightarrow v, s_2$, and also when $s, e_1 \Rightarrow \mathrm{false}, s_1$ and
  $s_1, e_3 \Rightarrow v, s_2$;
- if $s, e_1 \Rightarrow n_1, s_1$ and $s_1, e_2 \Rightarrow n_2, s_2$ with integers $n_1$ and $n_2$, then $s, e_1 + e_2 \Rightarrow n_1 + n_2, s_2$ and $s, e_1 - e_2 \Rightarrow n_1 - n_2, s_2$, and
  $s, (e_1 = e_2) \Rightarrow b, s_2$, where $b$ is $\mathrm{true}$ if $n_1 = n_2$ and $\mathrm{false}$ otherwise;
- $s, {!e} \Rightarrow n, s_1$ when $s, e \Rightarrow \ell, s_1$, $\ell \in \mathrm{dom}(s_1)$ and $s_1(\ell) = n$;
- $s, (e_1 := e_2) \Rightarrow (), s_2[\ell \mapsto n]$ when $s, e_1 \Rightarrow \ell, s_1$ and $s_1, e_2 \Rightarrow n, s_2$ with an integer $n$;
- $s, \mathrm{ref}\ e \Rightarrow \ell, s_1[\ell \mapsto n]$ when $s, e \Rightarrow n, s_1$ with an integer $n$ and $\ell \notin \mathrm{dom}(s_1)$, for every such $\ell$;
- $s, (e_1 == e_2) \Rightarrow b, s_2$ when $s, e_1 \Rightarrow \ell_1, s_1$ and $s_1, e_2 \Rightarrow \ell_2, s_2$, where $b$ is $\mathrm{true}$ if $\ell_1 = \ell_2$ and $\mathrm{false}$ otherwise;
- $s, (e_1 ; e_2) \Rightarrow v, s_2$ when $s, e_1 \Rightarrow v_1, s_1$ and $s_1, e_2 \Rightarrow v, s_2$;
- $s, (e_1, e_2) \Rightarrow (v_1, v_2), s_2$ when $s, e_1 \Rightarrow v_1, s_1$ and $s_1, e_2 \Rightarrow v_2, s_2$;
- $s, \mathrm{fst}\ e \Rightarrow v_1, s_1$ and $s, \mathrm{snd}\ e \Rightarrow v_2, s_1$ when $s, e \Rightarrow (v_1, v_2), s_1$;
- $s, e_1\ e_2 \Rightarrow v, s_3$ when $s, e_1 \Rightarrow \mathrm{fun}(x : ty) \to e, s_1$ and $s_1, e_2 \Rightarrow v_2, s_2$ and $s_2, e[v_2/x] \Rightarrow v, s_3$;
- $s, e_1\ e_2 \Rightarrow v, s_3$ when $s, e_1 \Rightarrow F, s_1$ for a recursive function $F = \mathrm{fun}\ f = (x : ty) \to e$, and $s_1, e_2 \Rightarrow v_2, s_2$ and $s_2, e[v_2/x][F/f] \Rightarrow v, s_3$ (first $x$ is replaced, then $f$);
- $s, \mathrm{let}\ x = e_1\ \mathrm{in}\ e_2 \Rightarrow v, s_2$ when $s, e_1 \Rightarrow v_1, s_1$ and $s_1, e_2[v_1/x] \Rightarrow v, s_2$.

The rules apply to every state $s$ and every expression $e$: it is not required that $e$ is closed or that the locations occurring in $e$ lie in $\mathrm{dom}(s)$.

See [Type preservation for evaluation in the ML fragment with integer references](type-preservation-for-evaluation-in-the-ml-fragment.md) for the types of $e$ and $v$.

## Remarks

The source's claims beyond the statement above. The rules are in the style of the Definition of Standard ML, with the environment substituted in. The relation of the source is restricted to closed $e$ and
closed canonical $v$ with $\mathrm{loc}(e) \subseteq \mathrm{dom}(s)$ and $\mathrm{loc}(v) \subseteq \mathrm{dom}(s')$, where $\mathrm{loc}(e)$ is the set of locations occurring in $e$; evaluation then gives
$\mathrm{dom}(s) \subseteq \mathrm{dom}(s')$.

## Sources

- A. M. Pitts, *Operational semantics and program equivalence*, in G. Barthe, P. Dybjer, L. Pinto and J. Saraiva (eds.), *Applied Semantics*, LNCS 2395, Springer, 2002, 378–412, <https://doi.org/10.1007/3-540-45699-6_8>: Section 3 (Figures 2 and 3) and Appendix A, Sections A.1–A.4.
