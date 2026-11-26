import PrimePrimitiveRoot

example : ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := JSP818.erdos_985

#check @JSP818.erdos_985
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms JSP818.basicFiniteInput_verified
#print axioms JSP818.erdos_985_of_grh
#print axioms JSP818.erdos_985
