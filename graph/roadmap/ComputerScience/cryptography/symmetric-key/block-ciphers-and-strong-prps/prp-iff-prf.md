# A block cipher with super-polynomial block space is a PRP iff it is a PRF

Let $E$ be a [block cipher](block-cipher.md) with block length $b(n)$ such that $2^{-b(n)}$ is [negligible](../../security-games/asymptotic-security/negligible-adv.md). Then $E$ is a [pseudorandom permutation](../pseudorandom-permutations/prpsecure.md) if and only if it is a [pseudorandom function](../pseudorandom-functions/prfsecure.md) (viewed as a keyed function $\{0,1\}^{b(n)} \to \{0,1\}^{b(n)}$). In both cases the distinguishers are the [efficient randomized adaptive ones](pptforward.md) with forward queries alone, and their numbers of coins may be any polynomial in $n$.

For every $n$ and every distinguisher that makes at most $Q$ queries and draws its coins uniformly from a finite nonempty set, efficient or not, the [PRP advantage](../pseudorandom-permutations/prp-advantage.md) and the [PRF advantage](../pseudorandom-functions/prf-advantage.md) against $E$ at the parameter $n$ differ by at most $\binom{Q}{2}/2^{b(n)}$.

## Proof sketch

The real experiments of the two advantages coincide. By the switching lemma, the ideal permutation and the ideal function are distinguished with advantage at most $\binom{Q}{2}/2^{b(n)}$ by $Q$ queries. This gives the bound on the difference. An efficient distinguisher has, for all coins and every oracle, the same output as one that makes at most polynomially many queries. The two advantages depend only on these outputs, so their difference is negligible, and both directions follow.

The proof uses [Switching lemma with the birthday bound](../../security-games/lazy-sampling-and-the-prp-prf-switching-lemma/switching-lemma-le.md) and [A PRP family is a PRF family](../pseudorandom-permutations/prf-secure-of-prp-secure.md).

## Sources

- M. Bellare and P. Rogaway, "The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs", Advances in Cryptology (EUROCRYPT 2006), LNCS 4004, Springer, 2006, pp. 409–426, the PRP/PRF Switching Lemma, bound $q(q-1)/2^{n+1}$ (Lemma 1 of the full version).
- M. Bellare, J. Kilian and P. Rogaway, "The Security of the Cipher Block Chaining Message Authentication Code", Journal of Computer and System Sciences 61(3), 2000, pp. 362–399, Proposition 2.5 (PRF insecurity of a family of permutations is at most its PRP insecurity plus $q(q-1)/2^{l+1}$).
