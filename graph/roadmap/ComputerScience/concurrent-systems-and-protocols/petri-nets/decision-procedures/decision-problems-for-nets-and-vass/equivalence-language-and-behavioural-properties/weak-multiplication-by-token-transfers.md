# Weak multiplication by token transfers in an ordinary Petri net

Use data places $A,B,S,Y$ and four separate control places $o,i,r,e$.
For any $a,b\in\mathbb N$, put $a$ tokens in $A$, $b$ in $B$, one in
$o$ and zero elsewhere. In the following complete transition list each
side names the places from which one token is consumed or to which one
token is added. A place on both sides requires a token and gets it back.

$$
\begin{aligned}
o+A &\to i         & o &\to e \\
i+B &\to i+S+Y     & i &\to r \\
r+S &\to r+B       & r &\to o .
\end{aligned}
$$

Among all reachable markings with a token in $e$, the largest possible
number of tokens in $Y$ is $ab$. There is no requirement to finish a
transfer before changing control places, or to empty any data place
before reaching $e$. The claim includes $a=0$ or $b=0$.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)

## Proof depends on

None.

## Expansion

Check the upper bound when a transfer or its return stops early.
Verify that the maximum is attained even when one input is zero.

## Sources

This multiplication bound is derived here using the linked firing
conventions. The [survey credit](ordinary-marking-inclusion-is-undecidable.md#sources)
concerns the general weak computation idea.
