# A pair of ReLU neurons signals the halting time

For any deterministic Turing machine $M$ there is a rational single-layer ReLU network over $\{a\}$ with two distinguished neurons $i,j$. For every word $s\in\{a\}^*$ and every time $0\le t\le |s|$, the difference $h_{s,t}(i)-h_{s,t}(j)$ is $1$ if $M$ first halts on empty input after exactly $t$ steps and $0$ otherwise. If $M$ never halts on empty input the difference is always zero in this time range.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [Hidden states of a single-layer recurrent neural network](hidden-states-of-a-single-layer-rnn.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [A ReLU network runs a Turing machine in real time](a-relu-network-runs-a-turing-machine-in-real-time.md)

## Expansion

The page listed under Proof depends on gives the network by an algorithm from a finite machine description, with all initial values $0$, as the reductions need, and with the difference $1$ exactly at the halting step. So the time $T$ of the pulse is the number of steps until the machine halts, it does not depend on the word, and the difference is $0$ at all other times reached by the word, and always $0$ if the machine never halts. It remains to compare this construction with the one of the source, which goes through saturated networks.

## Related results

- [A saturated recurrent network signals the halting time](saturated-rnn-halting-signal.md) and [Two ReLU neurons simulate a saturated neuron](relu-pairs-for-saturated-neurons.md): together they give the statement in the way of the source.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Corollary 5, p. 2265 (existence); Example 3, p. 2264 (initial values), and the reduction before Theorem 6, p. 2266 (use of the simulation).
