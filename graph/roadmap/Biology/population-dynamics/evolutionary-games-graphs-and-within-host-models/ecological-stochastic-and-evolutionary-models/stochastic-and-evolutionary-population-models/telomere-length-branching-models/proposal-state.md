# Proposal State

Type and age after `n` proposals. At each proposal the age advances by its waiting time; if the
acceptance coordinate is then below `b / B`, the type is drawn using `draw` and the age is reset
to zero. Let `0 < B` and `b ≤ B`, let `b` and `draw` be measurable, and let `draw z` turn a uniform
coordinate into the child law at every state `z`. As all uniform coordinates are independent, the
reset then has conditional probability `b / B`, taken at the type and the advanced age, given the
previous state and the current waiting time, and this is uniformization of the lineage process with
jump rate `b`.
