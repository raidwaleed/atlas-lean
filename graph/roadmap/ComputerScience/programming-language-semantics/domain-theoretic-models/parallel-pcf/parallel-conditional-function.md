# The parallel conditional of the standard model

Let $A$ be a set, and let $A_\bot$ be $A$ together with a new element $\bot$. The *parallel conditional* on $A_\bot$ sends $p \in \{\bot, \mathit{tt}, \mathit{ff}\}$ and $x, y \in A_\bot$ to

$$
:\supset(p)(x)(y) =
\begin{cases}
x & \text{if } p = \mathit{tt},\\
y & \text{if } p = \mathit{ff},\\
x & \text{if } p = \bot \text{ and } x = y,\\
\bot & \text{if } p = \bot \text{ and } x \ne y.
\end{cases}
$$

For $A = \{\mathit{tt}, \mathit{ff}\}$ and for $A$ the set of natural numbers, $A_\bot$ is the ground domain $D_o$ or $D_\iota$ of the [standard model](standard-model-domains.md).

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 4, pages 236–237 (the interpretation of the parallel conditional on the two ground domains).
