import ExplicitTwist
import FiniteCases
import Main

/-! Public entry point for Erdős 985. -/

/-- Every odd prime admits a strictly smaller prime primitive root under Dirichlet GRH. -/
theorem JSP818.erdos_985_of_grh (grh : JSP818.DirichletGRH) (p : ℕ)
    (hp : p.Prime) (hne : p ≠ 2) : JSP818.HasSmallPrimeRoot p :=
  JSP818.erdos_985_of_grh_and_finite grh JSP818.basicFiniteInput_verified p hp hne

/-- Every odd prime has a strictly smaller prime primitive root. -/
theorem JSP818.erdos_985 (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    JSP818.HasSmallPrimeRoot p :=
  JSP818.erdos_985_of_grh LFunction_ne_zero_of_half_lt_re p hp hne

#check JSP818.erdos_985
#print axioms JSP818.erdos_985
