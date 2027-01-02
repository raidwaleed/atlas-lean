# Security of an acyclic encrypted-key chain

Let $\mathcal{E}$ be IND-CPA secure with secret keys of length $\ell_{sk}$. Then the public acyclic key chain of depth $L$ is computationally indistinguishable from the chain in which every link encrypts the all-zero word: for every adversary $\mathcal{A}$ there is an adversary $\mathcal{B}$ against $\mathcal{E}$ with

$$
\bigl|\Pr[\mathcal{A}(\text{real chain}) = 1] - \Pr[\mathcal{A}(\text{zero chain}) = 1]\bigr| \le 2 L\, \ell_{sk} \cdot \mathrm{Adv}^{\mathrm{ind\text{-}cpa}}_{\mathcal{E}}(\mathcal{B}),
$$

and for polynomially bounded $L$ and $\ell_{sk}$ the difference is negligible. The hybrids replace links from the end of the chain and, within one link, bits from the beginning of the secret; the order matters because when link $i$ is replaced, $sk_{i+1}$ is no longer encrypted anywhere and can serve as the challenge key.

## Remarks

Within one link the reduction is that of [Bit-by-bit encryption of words is IND-CPA secure](../pub-cpasecure-bitwise-scheme-with-time.md). Let $\mathcal{E}$ be an IND-CPA secure bit-encryption scheme and encrypt a word $x \in \{0,1\}^\ell$ by encrypting each bit independently under the same public key. For every adversary $\mathcal{A}$ distinguishing encryptions of two adaptively chosen words $x_0, x_1$ of length $\ell$ there is an adversary $\mathcal{B}$ against $\mathcal{E}$ such that

$$
\mathrm{Adv}(\mathcal{A}) \le 2\ell \cdot \mathrm{Adv}^{\mathrm{ind\text{-}cpa}}_{\mathcal{E}}(\mathcal{B}).
$$

For $\ell = 0$ there is only one word and the advantage is $0$; let $\mathcal{B}$ then submit two equal bits and give a fixed answer. Count only the steps of $\mathcal{A}$ and of the encryption routine, as on that page, and let $t_{\mathcal{A}}$ and $t_{\mathrm{Enc}}$ bound them for all keys, coins and inputs, for $\mathcal{A}$ in both of its phases together. Then $\mathcal{B}$ takes at most $t_{\mathcal{A}} + \ell\, t_{\mathrm{Enc}}$ steps. For $\ell \ge 1$, the $j$-th hybrid replaces the first $j$ bits of the word by zeros; $\mathcal{B}$ picks a pair $(b, j)$ uniformly from $\{0, 1\} \times \{1, \dots, \ell\}$, samples the other ciphertexts of the $j$-th hybrid of $x_b$ itself and inserts its challenge ciphertext at coordinate $j$, which is an encryption of the original bit or of zero according to the challenge bit: $\mathcal{B}$ submits the pair of bits $(x_{0,j}, 0)$ if $b = 0$ and $(0, x_{1,j})$ if $b = 1$, and returns the answer of $\mathcal{A}$.

## Proof sketch

(outline; not compared with the source's proof)

In the hybrid where links $i+1, \dots, L-1$ already encrypt zero, key $sk_{i+1}$ appears only through $pk_{i+1}$ and link $i$, so the reduction embeds its challenge public key as $pk_{i+1}$, generates all other keys itself, and splices the challenge ciphertext into link $i$; the bitwise-encryption hybrid handles each link.

## Depends on

- [Acyclic chains of encrypted secret keys](encrypted-key-chains.md)
- [CPA security of public-key encryption families](../../../security-games/asymptotic-security/pub-cpasecure.md)
- [Negligible advantage](../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [Bit-by-bit encryption of words is IND-CPA secure](../pub-cpasecure-bitwise-scheme-with-time.md)
- [Hybrid argument](../../../security-games/games-and-advantages/advantage-le-sum.md)

## Sources

- Craig Gentry, "Fully Homomorphic Encryption Using Ideal Lattices", Proceedings of the Forty-First Annual ACM Symposium on Theory of Computing, 2009.
