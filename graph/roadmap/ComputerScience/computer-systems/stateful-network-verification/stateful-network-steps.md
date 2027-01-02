# Steps of a stateful network

Fix a [stateful network](stateful-network.md). A semantics is given by two independent choices: channels are *ordered* (FIFO) or *unordered*, and middleboxes are *reverting* or not. For each of the four semantics, a [configuration](stateful-network-configuration.md) $(\sigma, \pi)$ can make the following steps. Each step is labelled by the channel $e$ that it uses.

- **A host sends.** If the source of $e$ is a host $h$ and $p \in P_h$, append $p$ at the end of $\pi(e)$.
- **A host receives.** If the destination of $e$ is a host and $\pi(e)$ is not empty, remove its first packet.
- **A middlebox processes a packet.** Let the destination of $e$ be a port $c$ of a middlebox $m$. Choose a packet $p$ in $\pi(e)$: the first one in the ordered semantics, any one in the unordered semantics. Choose a transition $\sigma(m) \xrightarrow{(p, c)/(p_i, c_i)_{i = 1..k}} s'$ of $m$, and for each $i$ a channel $e_i$ whose source is the port $c_i$ of $m$. Remove this occurrence of $p$ from $\pi(e)$, keeping the order of the other packets, and then, for $i = 1, \dots, k$ in turn, append $p_i$ at the end of the sequence of $e_i$. The new state of $m$ is $s'$; in the reverting semantics it may instead be the initial state $\sigma_I(m)$, with the same packets emitted. The page on [error reachability under ordered reverting semantics](ordered-reverting-error-reachability.md) uses a separate reset step instead.

Nothing else changes in a step; in particular, a host step changes no state, and a middlebox step changes only the state of $m$. A transition that emits on a port from which no channel starts cannot be used. A host takes the first packet in all four semantics.

The relaxations are justified for many real middleboxes, whose behaviour does not depend on packet order across channels or which can lose their state.

## Sources

- Kalev Alpernas, Roman Manevich, Aurojit Panda, Mooly Sagiv, Scott Shenker, Sharon Shoham and Yaron Velner, "Abstract Interpretation of Stateful Networks", in *Static Analysis (SAS 2018)*, Lecture Notes in Computer Science 11002, Springer, 2018, pp. 86–106, <https://doi.org/10.1007/978-3-319-99725-4_8>; arXiv:1708.05904v3, <https://arxiv.org/abs/1708.05904v3>: Section 3 ("Network Semantics": ordered transitions) and Section 3.3 (unordered and reverting semantics), in the numbering of the arXiv version.
