# replaceAll of a single letter multiplies unary words

Let $\Sigma$ be a finite alphabet, $a\in\Sigma$ a letter and $v\in\Sigma^*$ a word. For the [leftmost-longest replaceAll](leftmost-longest-replaceall.md) with the pattern $a$ and every $k\ge0$,

$$
\mathrm{replaceAll}(a^k,a,v)=v^k .
$$

In particular $\mathrm{replaceAll}(a^k,a,a^l)=a^{kl}$ for all $k,l\ge0$: on words of $a^*$, replaceAll with the pattern $a$ multiplies lengths.

## Depends on

- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)

## Proof depends on

- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md): the defining clauses for a pattern whose language does not contain the empty word.
- Word powers: $v^0$ is the empty word, $v\,v^{k-1}=v^k$ for $k\ge1$, and $(a^l)^k=a^{kl}$ (plain text).

## Expansion

- Formalize the multiplication of unary words by replaceAll of a letter.

## Sources

- The result is derived here.
