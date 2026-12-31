# A strict best-string witness of length three times the pulse time plus five

The best-string decision problem takes a rational single-layer ReLU recurrent neural network $R$ over a finite alphabet $\Sigma$ and a rational threshold $0 < c < 1$. The input gives the finite network tables in binary and the threshold by its numerator and positive denominator. It asks whether

$$\exists s\in\Sigma^*\quad R(s)>c.$$

There is no length bound or consistency promise. The empty word is eligible and equality with $c$ does not suffice. This problem is undecidable even with $\Sigma=\{a\}$ and $c=3/25$ fixed.

Specifically, consider a unary network with a termination signal $i,j$ and the three auxiliary coordinates, all five initially zero. Suppose there is an integer $T\ge 0$ such that on every word $a^m$ the signal difference $h_t(i)-h_t(j)$ is one at $t=T$ and zero otherwise, restricted to $0\le t\le m$. Then

$$R(a^{3T+5})>\frac16>\frac{3}{25}.$$

In particular a pulse at time zero gives a witness of length five. Without a pulse on any word there is no witness at threshold $3/25$. The decision problem does not require a maximizing word.

## Remarks

The source's claims beyond the statement above.

Chen et al. (2018), §4, Theorem 8, p. 2267 (not read; unverified), give the threshold $0.12$ and print the length $3T-5$ in the proof. The witness above uses $3T+5$ with the input boundary at time zero.

Under a consistency promise, Chen et al. (2018), Theorems 9–10, pp. 2267–2268 (not read; unverified), report decidability of the unbounded threshold question but no computable upper bound in terms of binary network size on the length of a shortest maximizer.

Under the same promise, problem 3 of Chen et al. (2018), §4, p. 2266 (not read; unverified), also takes a polynomial $P$ with $P(x)\ge x$ on positive integers and asks for a word of weight strictly above $c$ and length at most $P(|R|)$, where $|R|$ is the binary storage size. Chen et al. (2018), Theorem 11, pp. 2267–2268 (not read; unverified), report NP-completeness by a reduction from 3-SAT. This attribution gives no bound here for a polynomial supplied as part of the input.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md): the finite input tables and boundary convention.
- [The weighted language of a recurrent neural network](rnn-weighted-language.md): word weights include the final marker.
- [Consistency of a recurrent neural network](rnn-consistency.md): the promise excluded from the decision problem.
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): the decision convention for finite encodings.
- [A unary recurrent network with a termination signal](unary-rnn-with-a-termination-signal.md): the network in the witness bound.

## Proof depends on

- [Unary end logits before and after a single pulse](unary-end-logits-before-and-after-a-single-pulse.md): the two score regimes and the strict bound in the absence of a pulse.
- [Closed form of a finite geometric sum](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md): the two blocks of continuation factors.
- [Empty-input halting in the recurrent network reductions](empty-input-halting-in-rnn-reductions.md): the undecidable source problem.
- [A pair of ReLU neurons signals the halting time](relu-rnn-halting-signal.md): the single-pulse specification. The reduction needs an effective construction, allowing a delay relative to the simulated machine.
- [Two ReLU neurons simulate a saturated neuron](relu-pairs-for-saturated-neurons.md): conversion of a finite saturated simulation to ReLU updates.

## Expansion

Separate the finite-product estimate from the effective construction of the signal with zero initial values. For promised consistency, distinguish exact threshold comparison from a running-time bound. For the bounded variant, account for the encoding of the polynomial in the total input length and check the times selected by the gate in Chen et al. (2018), p. 2268 (not read; unverified).

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*][chen2018recurrent], NAACL-HLT 2018, vol. 1, §3, Example 3, pp. 2264–2265 (not read; unverified), for the network, §4, problems 1–3, p. 2266 (not read; unverified), and Theorem 8, p. 2267 (not read; unverified), for the strict decision problem and threshold. The finite witness bound and reduction are derived here.

[chen2018recurrent]: https://aclanthology.org/N18-1205.pdf
