# Failures-divergences denotation of a state

Let $p$ be a state of any labelled transition system over an arbitrary alphabet $\Sigma$ of ordinary events and two distinct additional labels, termination $\checkmark$ and silence $\tau$. Put $E=\Sigma\cup\{\checkmark\}$. Use the [observations of a process](traces-failures-and-divergences-of-a-process.md), in which silent steps are invisible and an observed word can contain $\checkmark$ only at the end.

Write $D$ for $\mathrm{divergences}(p)$ and $B$ for $\mathrm{failures}(p)$. The denotation of $p$ in the [failures-divergences model](the-failures-divergences-model.md) is

$$
\bigl(\mathrm{failures}_\bot(p),D\bigr)
=\bigl(B\cup(D\times\mathcal P(E)),D\bigr).
$$

Here $D$ consists exactly of words $uv$ where $u$ is an ordinary word along which $p$ can reach a state admitting an infinite sequence of silent steps and $v$ is any finite ordinary word with an optional final $\checkmark$. The suffix need not be executable. In particular, the first component admits every refusal on words in $D$, including refusals containing $\checkmark$.
