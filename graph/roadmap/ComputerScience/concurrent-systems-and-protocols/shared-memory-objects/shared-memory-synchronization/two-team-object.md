# The two-team object type

The *two-team type* $W$ has the states $\bot,A,B$, the operations $a$ and $b$ and the responses $A,B$. It is deterministic:

| state | $a$ | $b$ |
| --- | --- | --- |
| $\bot$ | returns $A$, new state $A$ | returns $B$, new state $B$ |
| $A$ | returns $A$, new state $A$ | returns $A$, new state $A$ |
| $B$ | returns $B$, new state $B$ | returns $A$, new state $A$ |

So if an object starts in $\bot$ and $b$ is applied at most once, then every operation returns the name of the first one. If $b$ is applied twice, the second $b$ returns $A$ whatever the first operation was.

## Depends on

- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)

## Expansion

Compare the type with the type `weak-sticky` of the article of Lo and Hadzilacos, which is cited on the page on [non-robustness](non-robustness-of-wait-free-consensus-hierarchies.md).

## Sources

The type is defined here.
