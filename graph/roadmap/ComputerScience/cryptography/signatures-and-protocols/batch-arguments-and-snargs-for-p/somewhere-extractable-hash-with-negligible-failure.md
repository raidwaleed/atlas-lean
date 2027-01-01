# Somewhere extractable hash functions with negligible failure probability

A somewhere extractable hash is a keyed hash with local openings whose key generation takes a hidden index $i$ and outputs, with the key, a trapdoor. Except with negligible probability over the key and the trapdoor, an extraction function recovers, from the trapdoor and any digest, the value that can be opened at position $i$, if there is one.

**Syntax.** Fix a set $\Sigma$, the alphabet. For a security parameter $\lambda\in\mathbb N$ and an input length $N$ write $[N]=\{1,\dots,N\}$. The data are:

- for each $\lambda$, $N$ and index $i\in[N]$, a discrete probability distribution $\mathrm{Gen}_{\lambda,N}(i)$ on pairs $(hk,td)$ of a key and a trapdoor;
- for each $\lambda$, $N$ and key $hk$, a [commitment scheme for vectors](../commitment-schemes/vector-commitments-and-the-position-binding-game/vector-commitment-scheme.md): a hash $H_{hk}:\Sigma^N\to\{0,1\}^{\ell(\lambda,N)}$, an opening $\mathrm{Open}_{hk}(x,j)\in\{0,1\}^{p(\lambda,N)}$ for each $x\in\Sigma^N$ and $j\in[N]$, and a verifier that accepts or rejects a value $u\in\Sigma$ at a position $j$ against a digest $c\in\{0,1\}^{\ell(\lambda,N)}$ with an opening $\pi\in\{0,1\}^{p(\lambda,N)}$. If it accepts, $\pi$ is a *valid local opening* of $c$ at $j$ to $u$;
- for each trapdoor $td$ and digest $c$, an extracted value $\mathrm{Ext}(td,c)\in\Sigma$.

Hashing, opening, verification and extraction are deterministic functions. Their efficiency is not part of the definition.

**Adversaries.** An index-hiding adversary for the parameter $\lambda$ draws random coins from a discrete distribution, chooses from them an input length $N$ and two indices $i_0,i_1\in[N]$, receives a key for the length $N$, without the trapdoor, and outputs a bit. Fix, for each $\lambda$, a nonempty set of coins, and a class $\mathcal A$ of *admissible* families of adversaries, one adversary for each $\lambda$. With the efficient families as $\mathcal A$, index hiding below is the computational indistinguishability of the keys.

**Definition.** The data form a *somewhere extractable hash* for $\mathcal A$ if all of the following hold, where [negligible](../../security-games/asymptotic-security/negligible-adv.md) means bounded above by a negligible function of $\lambda$.

1. (Short digests and openings.) $\ell(\lambda,N)$ and $p(\lambda,N)$ are $\mathrm{poly}(\lambda,\log N)$: for some polynomial $q$ with coefficients in $\mathbb N$ they are at most $q(\lambda+\lceil\log_2 N\rceil)$ for all $\lambda$ and $N$, where $\lceil\log_2 N\rceil$ is read as $0$ for $N=0$.
2. (Correctness.) For all $\lambda$, $N\le2^\lambda$ and $i\in[N]$, for every key $hk$ that $\mathrm{Gen}_{\lambda,N}(i)$ outputs with positive probability, and for all $x\in\Sigma^N$ and $j\in[N]$, $\mathrm{Open}_{hk}(x,j)$ is a valid local opening of $H_{hk}(x)$ at $j$ to $x_j$.
3. (Index hiding.) For every family in $\mathcal A$ whose input lengths satisfy $N\le2^\lambda$ for all coins, the absolute difference between the probabilities that the adversary outputs $1$ on a key generated at $i_0$ and on a key generated at $i_1$ is negligible.
4. (Statistical binding.) For all choices of $N_\lambda\le2^\lambda$ and $i_\lambda\in[N_\lambda]$, one for each $\lambda$, the probability that a key generated at $i_\lambda$ has a digest with two valid local openings at position $i_\lambda$ to different values is negligible.
5. (Extraction.) For all choices of $N_\lambda\le2^\lambda$ and $i_\lambda\in[N_\lambda]$, except with negligible probability over the pair $(hk,td)$ generated at $i_\lambda$, every digest $c$ and every value $u$ for which $c$ has a valid local opening at position $i_\lambda$ to $u$ satisfy $\mathrm{Ext}(td,c)=u$.

## Remarks

The source's claims beyond the statement above.

Conditions 1 to 4, which do not involve the trapdoor, say that the keys and hashes form a *somewhere statistically binding (SSB) hash* for $\mathcal A$. Condition 4 is about the existence of openings, so it holds even against an unbounded adversary. It holds in particular if no key that can be generated at an index $i$ has a digest with two valid local openings at position $i$ to different values. The form with this stronger condition is on [Somewhere extractable (somewhere statistically binding) hash functions](somewhere-extractable-hash.md).

Condition 5 implies condition 4, since two values with valid local openings are then both equal to $\mathrm{Ext}(td,c)$.

## Sources

- Pavel Hubáček, Daniel Wichs, "On the Communication Complexity of Secure Function Evaluation with Long Output", ITCS (2015) (the SSB notion and its construction).
- Arka Rai Choudhuri, Abhishek Jain, Zhengzhong Jin, "SNARGs for P from LWE", FOCS (2021), IACR ePrint 2021/808, Section 3.5 and Theorem 4 (somewhere extractable commitments for hidden sets of positions, from LWE).
- Yael Tauman Kalai, Vinod Vaikuntanathan, Rachel Yun Zhang, "Somewhere Statistical Soundness, Post-Quantum Security, and SNARGs", TCC (2021), Definition 3.1 and Theorem 3.3 (extractable SSB hashes).
