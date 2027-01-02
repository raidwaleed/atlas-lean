# Exponential two-way deterministic state cost of one-way liveness (claimed; open)

For $h\ge2$, the letters are binary relations on an $h$-element set. A word is live if the ordered relational product is nonempty, with the empty product the identity. Use read-only input bounded by distinct endmarkers, starting on the left marker, with moves left, stay or right and no transitions stepping out from a marker. Acceptance is reaching any head position in an accepting state by a finite run. A single nondeterministic automaton with $h+3$ states and no left moves recognizes the live language both when length-zero runs are allowed and when they are forbidden. Under either respective convention any deterministic $s$-state recognizer satisfies $2^{\lfloor(h-2)/31\rfloor}\le 4(s+b)^2$, with $b=1$ when zero steps are allowed and $b=2$ when a positive run is required.

**Status.** Open. The nondeterministic automaton in the statement has $h+3$ states and no left moves, so the statement would show that two-way deterministic automata can need exponentially many states to simulate one-way, and hence two-way, nondeterministic automata. Sakoda and Sipser conjectured these costs to be exponential in 1978; the question is open in the general case as of B. Guillon, G. Pighizzini, L. Prigioniero and D. Průša, arXiv:2103.05485 (2021), abstract and §1. OpenAI's published material claims the statement (not read; unverified).

## Depends on

- Ordered relation product and finite two-way tape computations, with two acceptance conventions.

## Proof outline

*Claimed argument (from the cited openai/math material; not read; unverified).*

Prove the small automaton and deterministic state counting separately, with explicit state overhead for converting between acceptance conventions. Check the empty word and the growing alphabet.

- Same-machine one-way recognition under both conventions and deterministic liveness state lower bound.

## Sources

- B. Guillon, G. Pighizzini, L. Prigioniero and D. Průša, *Converting nondeterministic two-way automata into small deterministic linear-time machines*, arXiv:2103.05485 (2021), <https://arxiv.org/abs/2103.05485>, abstract and §1 (the question of Sakoda and Sipser, open in the general case).
- [Comparator statement: `OAI.OneWayLiveness.main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneWayLiveness.lean#L95-L102)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/129.md)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
