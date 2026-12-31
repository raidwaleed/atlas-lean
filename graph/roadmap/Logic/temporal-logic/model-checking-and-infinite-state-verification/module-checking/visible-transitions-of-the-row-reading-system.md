# Visible transitions of the row-reading pushdown system

Let $\Lambda$ be a finite nonempty alphabet and $\mathcal S_\Lambda$ the [row-reading pushdown system](pushdown-system-reading-rows-from-its-stack.md). Observe the [visible parts of the control and stack](module-checking.md), not the proposition labels. At depth $d \geq 0$, counting symbols above the bottom marker $\flat$, write $T_d$ for the observation of either trunk control and $L_{\lambda,d}$ for that of letter $\lambda \in \Lambda$.

Two configurations have the same observation exactly when their depths agree and their controls are either both trunk controls or the same letter. Every representative of each class has exactly the following visible successors:

- From $T_d$, the only push target is $T_{d+1}$, and the internal targets are precisely $L_{\mu,d}$ for $\mu \in \Lambda$. There is no pop.
- From $L_{\lambda,d+1}$, only pops are possible, with targets precisely $L_{\mu,d}$ for $\mu \in \Lambda$.
- From $L_{\lambda,0}$ there is no move.

The system is also *stable* at the level of controls and stack tops. For any two configurations with the same visible control and the same visible top (taking $\flat$ as the top of an empty stack), each move of either has a match from the other with the same kind of move, the same visible target control and, for a push, the same visible part of the pushed symbol. The two depths need not agree.

## Depends on

- [An open pushdown system that reads rows of letters from its stack](pushdown-system-reading-rows-from-its-stack.md)
- [Module checking](module-checking.md)

## Proof depends on

None.

## Expansion

A good expansion gives a separate definition of stability for open pushdown systems and characterizes indistinguishable stacks when all stack symbols have the same nonempty visible part.

## Sources

- L. Bozzelli, *New results on pushdown module checking with imperfect information*, in GandALF 2011, Electronic Proceedings in Theoretical Computer Science 54 (2011), 162–177, <https://doi.org/10.4204/EPTCS.54.12>, Section 2, in the numbering of arXiv:1106.1239v1 (not read; unverified), for open pushdown systems.

The visible transition quotient and stability of the [row-reading system](pushdown-system-reading-rows-from-its-stack.md) are derived here.
