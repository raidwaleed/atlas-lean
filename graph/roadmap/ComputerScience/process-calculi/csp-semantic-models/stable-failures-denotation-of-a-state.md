# Stable failures denotation of a state

Fix an alphabet $\Sigma$ of ordinary events, with two additional, distinct labels: termination $\checkmark$ and the silent action $\tau$. Let $p$ be a state of any labelled transition system over these labels.

Using the [observations of a process](traces-failures-and-divergences-of-a-process.md), the denotation of $p$ in the [stable failures model](the-stable-failures-model.md) is

$$
\bigl(\mathrm{traces}(p),\mathrm{failures}(p)\bigr).
$$

The first component consists of the [traces](the-traces-model.md) of $p$: finite words of ordinary events with an optional final $\checkmark$ that a run from $p$ can produce after silent steps are erased. The second uses the failures themselves, without adding refusals on account of divergence.
