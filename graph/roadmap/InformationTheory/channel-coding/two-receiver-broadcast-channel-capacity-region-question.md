# Capacity region of the two-receiver broadcast channel (open problem)

Describe, for every [two-receiver discrete memoryless broadcast channel](two-receiver-discrete-memoryless-broadcast-channel.md), its private-message capacity region: the closure of the rate pairs at which a sender can deliver independent messages to the two receivers with average error probability tending to zero.

## What would settle it

For every such channel, a proposed region given explicitly in terms of the channel law, and not merely as a restatement of the definition as a limit over all codes, together with a proof that it, or its closure, equals the private-message capacity region: every achievable rate pair lies in the proposed region (converse), and every pair of the proposed region is a limit of achievable rate pairs (achievability). The alphabets, the channel law, the messages and the average-error convention are those of the linked definition. The proof must come from a settling source; preprints alone settle nothing. A settled answer for a smaller class of channels is progress but does not settle the question.

## Depends on

- [Two-receiver discrete memoryless broadcast channel and its private-message capacity region](two-receiver-discrete-memoryless-broadcast-channel.md)
- [Mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Conditional mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

None.

## Status

As of 2026-12-28, from the sources below (read on 28 December 2026), no description of the capacity region has been found for general two-receiver broadcast channels: El Gamal and Kim state this in their lecture notes (Lecture Notes 5, p. 5–4; Lecture Notes 9, p. 9–2). The region is known for some classes of channels: for [degraded channels](degraded-broadcast-channel-capacity-region.md), and for [semi-deterministic channels](semi-deterministic-broadcast-channel-capacity-region.md), on which [Marton's inner bound](marton-inner-bound-for-the-two-receiver-broadcast-channel.md), an achievable region for every channel, is tight.

The unrefereed preprint of Huang, Liu and Liu reports channels on which Marton's inner bound, which it describes as the best known achievable region and whose tightness it describes as open since 1979, falls strictly short of the capacity region (arXiv:2608.19869v1, abstract); when read, its listing showed no acceptance note or journal reference. That result would not determine the capacity region.

## Expansion

Making the question precise needs Marton's inner bound with a common auxiliary variable $U_0$, stated from a source that has been read, together with that source's account of what remains open about it. The bound on [its own page](marton-inner-bound-for-the-two-receiver-broadcast-channel.md) is the private-message form with two auxiliary variables and no common one.

## Related results

- [Capacity region of the degraded two-receiver broadcast channel](degraded-broadcast-channel-capacity-region.md)
- [Marton's inner bound for the two-receiver broadcast channel](marton-inner-bound-for-the-two-receiver-broadcast-channel.md)
- [Marton's inner bound is tight for semi-deterministic two-receiver broadcast channels](semi-deterministic-broadcast-channel-capacity-region.md)

## Sources

- Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010): Lecture Notes 5, p. 5–4 (the general region is open); Lecture Notes 9, p. 9–2 (the general region is open). <https://arxiv.org/abs/1001.3404v4>
- Mian Huang, Yanxiao Liu and Yi Liu, *Sub-optimality of Marton's Inner Bound for the Two-Receiver Broadcast Channel*, arXiv:2608.19869v1 (2026), abstract. The paper is an unrefereed preprint. <https://arxiv.org/abs/2608.19869v1>
