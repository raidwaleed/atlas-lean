# Preorder walk with an accumulator

Let $F$ be a [rooted forest](forest.md) with vertex labels in any type $\alpha$,
and let $a$ be any list of labels in $\alpha$. Labels may repeat. The preorder
walk with accumulator $a$ returns a list and charges time in nonnegative
integer units, not distance travelled.

- If $F$ is empty, return $a$ with no time charge.
- Otherwise, let $v$ be the first root, $C$ the forest of its children and
  $S$ the forest of the remaining trees. Charge one time unit. First walk $S$
  with accumulator $a$ to obtain a list $b$. Then walk $C$ with accumulator
  $b$ to obtain a list $c$. Return $v$ prepended to $c$.

See the [returned list](preorder-walk-aux-ret.md) and the
[time charged by the walk](preorder-walk-aux-time.md).

## Remarks

The source's claims beyond the statement above.

The walk never appends lists: it passes each suffix intact and prepends one
label per nonempty call. In the ordinary unit-cost model for the untimed
structural recursion, inspecting a constructor, passing a reference and
prepending a label each take constant work. The work is linear in the number
of nodes of $F$, with constant work for the empty forest.
