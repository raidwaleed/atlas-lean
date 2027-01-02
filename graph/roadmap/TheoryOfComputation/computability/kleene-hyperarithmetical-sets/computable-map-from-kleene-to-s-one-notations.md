# A computable map from Kleene notations to S-one notations under an s-m-n hypothesis

Use $O$, $|a|_O$ and the enumeration $e\mapsto\varphi_e$ of [Kleene's system of ordinal notations](kleene-ordinal-notations.md), and $S_1$, $|b|$, the finite-ordinal codes $t_O$ and Moschovakis's enumeration $e\mapsto\{e\}$ of [the S-one presentation](s-one-hyperarithmetical-codes.md). Suppose that Moschovakis's enumeration has the s-m-n property: for every partial computable $F\colon\mathbb N^2\rightharpoonup\mathbb N$ there is a total computable $g\colon\mathbb N\to\mathbb N$ with $\{g(c)\}(y)\simeq F(c,y)$ for all $c,y$.

Then there is a partial computable function $\tau\colon\mathbb N\rightharpoonup\mathbb N$ such that for every $a\in O$ the value $\tau(a)$ is defined, $\tau(a)\in S_1$ and $|\tau(a)|=|a|_O$. It can be chosen with $\tau(1)=1$, $\tau(2^b)\simeq2^{\tau(b)}$ for $b\ge1$, and $\tau(3\cdot5^e)=3\cdot5^{g(e)}$ for a total computable $g$ with $\{g(e)\}(t_O)\simeq\tau(\varphi_e(t))$ for all $e$ and $t$.

## Remarks

At a limit the $O$ program is evaluated at all $t$, while the $S_1$ program is read at the finite-ordinal codes $t_O$. The map sends the $t$-th term of the $O$ sequence to the value at $t_O$ and translates the subordinate notations by $\tau$ itself.

## Depends on

- [Kleene's system of ordinal notations](kleene-ordinal-notations.md)
- [The S-one presentation of hyperarithmetical codes](s-one-hyperarithmetical-codes.md)

## Proof depends on

- [Rogers's fixed-point theorem for acceptable numberings](../undecidable-properties-of-programs/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md), for $\tau$
- [Parametrized s-m-n theorem](../exists-computable-code.md), for the s-m-n property of $\varphi$

## Expansion

The statement and its proof are derived here; no further steps need pages. Its hypothesis, the s-m-n property of Moschovakis's enumeration, has no page yet.

## Sources

- The statement and its proof are derived here.
