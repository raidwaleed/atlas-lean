# Complementing alternating automata by dualization

The *dual* $\bar\theta$ of a positive Boolean formula $\theta$ exchanges $\wedge$ with $\vee$ and $\mathrm{true}$ with $\mathrm{false}$, and keeps every variable. For an
[alternating automaton](alternating-automata-on-finite-words.md) $\mathcal{A} = (\Sigma, S, s_0, \rho, F)$ on finite words, the automaton
$\bar{\mathcal{A}} = (\Sigma, S, s_0, \bar\rho, S \setminus F)$ with $\bar\rho(s, a) = \overline{\rho(s, a)}$ accepts exactly
$\Sigma^* \setminus L(\mathcal{A})$, where $L(\mathcal{A})$ is the set of words on which $\mathcal{A}$ has an accepting run from $s_0$. A [run](finite-word-runs.md) is accepting if each of its nodes that is reached after the whole word has been read is labelled by a state in the set of final states; a branch that stops earlier, at a node without children, has no such condition.

## Proof sketch

A set $X \subseteq S$ satisfies a formula $\theta$ if $\theta$ is true when exactly the variables in $X$ are true. By induction on $\theta$, the complement $S \setminus X$ satisfies $\bar\theta$ if and only if $X$ does not satisfy $\theta$.

For a word $w$ let $B(w)$ be the set of states from which $\mathcal{A}$ has an accepting run on $w$. Then $B(\varepsilon) = F$, and $s \in B(aw)$ [if and only if](exists-accepting-iff.md) $B(w)$ satisfies $\rho(s, a)$, since satisfaction is monotone in the set of states. So by induction on $w$ the corresponding set for $\bar{\mathcal{A}}$ is $S \setminus B(w)$. Since $w$ is in the [language](mem-language-iff.md) $L(\mathcal{A})$ if and only if $s_0 \in B(w)$, the automaton $\bar{\mathcal{A}}$ accepts $w$ if and only if $\mathcal{A}$ does not.

## Remarks

Complementation of alternating automata is therefore linear in size: $\bar{\mathcal{A}}$ has the same states as $\mathcal{A}$, and each formula $\bar\rho(s, a)$ has as many symbols as $\rho(s, a)$ (derived here).

## Sources

- M. Y. Vardi, "An automata-theoretic approach to linear temporal logic", in *Logics for Concurrency: Structure versus Automata*, Lecture Notes in Computer Science 1043, Springer, 1996, pp. 238–266; numbering from the author's posted version, <https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf>: Section 2.5, the definition of the dual operation and Proposition 17.
