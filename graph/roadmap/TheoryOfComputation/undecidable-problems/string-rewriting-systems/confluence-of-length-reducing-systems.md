# Confluence of length-reducing string rewriting systems

Let $A$ be a finite alphabet and let $R$ be a finite set of [rewriting rules](rule.md) over $A$ that is *length-reducing*, that is, $|l| > |r|$ for every rule $(l, r) \in R$. Write $x \to_R y$ if $x$ rewrites to $y$ in [one step](step.md) of $R$, and let $\to_R^*$ be the reflexive and transitive closure of $\to_R$. Two words $y$ and $z$ are *joinable* if there is a word $w$ with $y \to_R^* w$ and $z \to_R^* w$. The system $R$ is *confluent* if $y$ and $z$ are joinable whenever $x \to_R^* y$ and $x \to_R^* z$ for some word $x$.

The *critical pairs* of $R$ are the following pairs of words, for any two rules $(l_1, r_1), (l_2, r_2) \in R$, equal or different, and any words $x, y, z \in A^*$:

- $(r_1 z, \, x r_2)$, if $l_1 = xy$ and $l_2 = yz$ with $y$ nonempty;
- $(r_1, \, x r_2 z)$, if $l_1 = x l_2 z$.

Then $R$ is confluent if and only if the two words of every critical pair of $R$ are joinable. In particular, there is an algorithm that decides, for every finite alphabet $A$ and every finite length-reducing set $R$ of rules over $A$, whether $R$ is confluent.

## Expansion

The two words of a critical pair result from one word, $xyz$ or $l_1$, in one step each, so they are joinable if $R$ is confluent. Conversely, let every critical pair be joinable, and let two rules be applied to one word. If the places where they are applied do not overlap, the results are joined by applying the other rule to each. If they overlap, the two results are the words of a critical pair, in one order or the other, inside a common context, and they are joinable. So $R$ is locally confluent, and as every step makes the word shorter, Newman's lemma shows that $R$ is confluent. There are finitely many critical pairs, and each word has finitely many descendants, so one can test whether a critical pair is joinable. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Book and Otto for the theorem that confluence of finite length-reducing string rewriting systems is decidable, compare the statement with it, in particular the definition of critical pairs, and give the place.

## Depends on

- [Rewriting rules](rule.md)
- [One-step rewriting](step.md)
- [Derivations in a string rewriting system](derives.md)

## Proof depends on

- [Newman's lemma](../../../Logic/first-order-logic/term-rewriting/newman-s-lemma.md)

## Related topics

- [Critical pair lemma](../../../Logic/first-order-logic/automated-deduction/critical-pair-lemma.md)

## Sources

- R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993 (not read; unverified).
