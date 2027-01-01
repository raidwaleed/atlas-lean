# Reduced, reversible and semicommutative rings

Let $R$ be a [ring with identity](../../../../rings-and-fields/ring-with-identity.md), not necessarily commutative. The ring $R$ is called

- reduced if $a^2 = 0$ implies $a = 0$, for all $a \in R$;
- reversible if $ab = 0$ implies $ba = 0$, for all $a, b \in R$;
- semicommutative if $ab = 0$ implies $arb = 0$ for every $r \in R$, for all $a, b \in R$.

Every reduced ring is reversible, and every reversible ring is semicommutative. Neither implication can be reversed: there is a reversible ring that is not reduced, and there is a semicommutative ring that is not reversible.

## Expansion

If $R$ is reduced and $ab = 0$, then $(ba)^2 = b(ab)a = 0$, so $ba = 0$. If $R$ is reversible and $ab = 0$, then $ba = 0$, so $b(ar) = 0$ for every $r \in R$, and by reversibility $arb = 0$. The ring $\mathbb{Z}/4\mathbb{Z}$ is commutative, so it is reversible, and it is not reduced, because $2^2 = 0$. For the last claim let $K$ be a field, and let $T$ be the ring of the upper triangular $3 \times 3$ matrices over $K$ whose three diagonal entries are equal. An element of $T$ is invertible in $T$ or strictly upper triangular, and a product of three strictly upper triangular $3 \times 3$ matrices is zero. Let $ab = 0$ in $T$. If $a$ or $b$ is invertible, the other one is zero. Otherwise both are strictly upper triangular, and for $r = s + u$ with a scalar matrix $s$ and a strictly upper triangular $u$ one gets $arb = s\,ab + aub = 0$. So $T$ is semicommutative. For the matrix units one has $E_{23} E_{12} = 0$ and $E_{12} E_{23} = E_{13} \ne 0$, so $T$ is not reversible. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Cohn's article for reversible rings and for their relation to reduced rings, compare the definition and the first implication with it and give the place.

## Depends on

- [Ring with identity](../../../../rings-and-fields/ring-with-identity.md)

## Proof depends on

None.

## Related topics

- [Armendariz's theorem on reduced rings](armendariz-theorem-on-reduced-rings.md)

## Sources

- P. M. Cohn, "Reversible rings", *Bulletin of the London Mathematical Society* 31 (1999), 641–648 (not read; unverified).
