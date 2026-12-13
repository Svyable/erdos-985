import Solution

/- Axiom audit for the Dec 10 farm batch-1 closes (research/farm-985-erdos-985).
Expected: standard axioms only `[propext, Classical.choice, Quot.sound]` for
`cBach_le_seven_ninths`, `finite_check_le_2791`, `exists_prime_primitive_root`,
`finite_check_sound`, `mtt16_thm2_algebra`; `sorryAx` present (via the upstream
`mtt16_corollary4` / `mtt16_algorithm1` sorries) for `erdos_985_sqrt_bound`
and `erdos_985`. -/

#print axioms Erdos985.cBach_le_seven_ninths
#print axioms Erdos985.finite_check_le_2791
#print axioms Erdos985.exists_prime_primitive_root
#print axioms Erdos985.finite_check_sound
#print axioms Erdos985.mtt16_thm2_algebra
#print axioms Erdos985.erdos_985_sqrt_bound
#print axioms Erdos985.erdos_985
