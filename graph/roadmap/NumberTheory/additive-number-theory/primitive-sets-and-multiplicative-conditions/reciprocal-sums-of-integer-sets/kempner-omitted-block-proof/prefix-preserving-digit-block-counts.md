# A prefix that preserves digit block counts under zero padding

Let $B\ge 3$ be an integer and $w$ a nonempty word on the digits $0,\ldots,B-1$.
Read words from most to least significant digit. Choose $c\in\{1,2\}$ different
from the first nonzero digit of $w$ if there is one. If $w$ consists entirely
of zeros, either choice is allowed.

For a positive integer $n$, let $D(n)$ be its number of base-$B$ digits and
$u_w(n)$ the number of contiguous occurrences of $w$ in those digits without
leading zeros, counting overlaps. Let $a_{w,B}$ count occurrences with arbitrary
leading zeros unless $w$ consists entirely of zeros, in which case it uses no
padding. Then the map on positive integers

$$
F(n)=cB^{D(n)}+n
$$

is injective and satisfies, for every $n\ge 1$,

$$
a_{w,B}(F(n))=u_w(n),\qquad n<F(n)\le (1+cB)n.
$$

## Depends on

- [Digits from repeated division](../../../../digits-numeration/digit-properties/base-expansions-of-natural-numbers/digits-from-repeated-division.md), read in reverse order here.
- [Occurrences of a digit block in a base-$B$ expansion](../../../../digits-numeration/digit-properties/digit-block-occurrences.md), for $a_{w,B}$.

## Proof depends on

- [Value of a concatenation of digit lists](../../../../digits-numeration/digit-properties/base-expansions-of-natural-numbers/value-of-concatenated-digit-lists.md)
- [Recovering a digit list from its value](../../../../digits-numeration/digit-properties/base-expansions-of-natural-numbers/recovering-a-digit-list-from-its-value.md)
- [Lower power threshold for digit length](../digit-length-power-threshold.md)

## Expansion

Distinguish occurrences starting in the original digits from those starting at
the added digit or in the padding. Check the all-zero word separately.

## Sources

The convention for $a_{w,B}$ is that of the digit block definition above.
The injection and its properties are derived here.
