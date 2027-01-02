# MULTIPLE KNAPSACK as a decision problem

MULTIPLE KNAPSACK accepts a bitstring exactly when the decoder of the canonical bitstring encoding of multiple-knapsack instances returns a feasible instance. Under this encoding, a correctly framed natural-number field can end in a false bit and still decode, even though the encoder never produces that field; the bitstring is then accepted exactly when the decoded instance is feasible. Bitstrings that this decoder cannot read are rejected.
