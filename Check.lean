import Interval

/-! A separate statement check. The target is elaborated independently of
the abbreviation Sharp. Only already checked declarations are used here. -/
open Filter Finset Asymptotics
open scoped Pointwise Topology

example : (fun N : ℕ => (((powersetCard (Nat.sqrt N) (Icc 1 N)).sup
    (fun A => #((A+A) ∩ Icc 1 N)) : ℕ) : ℝ)) ~[atTop] (fun N => (N:ℝ) / 2) :=
  @Truncated.erdos_819

example : Tendsto (fun N : ℕ => (((powersetCard (Nat.sqrt N) (Icc 1 N)).sup
    (fun A => #((A+A) ∩ Icc 1 N)) : ℕ) : ℝ) / (N:ℝ)) atTop (𝓝 (1/2 : ℝ)) :=
  @Truncated.limit_half

#print Truncated.best
#print Truncated.score
#print Truncated.erdos_819
#print axioms Truncated.erdos_819
#print axioms Truncated.limit_half
#print axioms Truncated.from_oversized
#print axioms Truncated.attained
#print axioms Truncated.lift_progressions
#print axioms Truncated.loss_mono
#print axioms Truncated.cyclic_input


#print axioms Truncated.interval_implies_sharp
