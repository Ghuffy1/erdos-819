import TruncatedSums

/-! The exact implication from Theorem 1.2 to Theorem 1.1.
Theorem 1.2 itself is a separate, written construction. This module
is not imported by the unconditional proof of the main theorem. -/
namespace Truncated
open Filter Finset
open scoped Topology Pointwise

/-- The positive margin 3/2 > √2 absorbs both rounding errors. -/
theorem interval_implies_sharp
    (S : ℕ → Finset ℕ)
    (inside : ∀ᶠ M : ℕ in atTop, S M ⊆ Icc 1 M)
    (size : Tendsto (fun M : ℕ => ((S M).card : ℝ) / Real.sqrt M)
                    atTop (𝓝 (3/2:ℝ)))
    (defect : Tendsto (fun M : ℕ => ((loss (S M):ℝ)/2) / (M:ℝ))
                      atTop (𝓝 (0:ℝ))) : Sharp := by
  apply from_oversized
  intro η hη
  have half : Tendsto (fun N : ℕ => N/2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with N hN
    omega
  have enough := size.eventually (Ioi_mem_nhds (by norm_num : (10/7:ℝ) < 3/2))
  have few := defect.eventually (Iio_mem_nhds hη)
  filter_upwards [half.eventually inside,half.eventually enough,half.eventually few,
    eventually_ge_atTop 50] with N hsub hsize hdef hn
  let M := N/2
  have hm : 25 ≤ M := by unfold M; omega
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hr : 0 < Real.sqrt (M:ℝ) := Real.sqrt_pos.mpr hp
  refine ⟨S M,hsub,?_,?_⟩
  · have e : (10/7:ℝ) < ((S M).card : ℝ) / Real.sqrt M := hsize
    have sqr := pow_le_pow_left₀ (by positivity) ((lt_div_iff₀ hr).mp e).le 2
    rw [mul_pow,Real.sq_sqrt hp.le] at sqr
    have b : (N:ℝ) ≤ 2*(M:ℝ)+1 := by
      exact_mod_cast (show N ≤ 2*M+1 by unfold M; omega)
    have c : (25:ℝ) ≤ M := by exact_mod_cast hm
    have d : (N.sqrt:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have bound : (N.sqrt:ℝ)^2 ≤ ((S M).card:ℝ)^2 := by linarith
    have le : N.sqrt^2 ≤ (S M).card^2 := by exact_mod_cast bound
    exact le_of_not_gt fun h => not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) le
  · have h : ((loss (S M):ℝ)/2)/(M:ℝ) < η := hdef
    have b : 2*(M:ℝ) ≤ N := by exact_mod_cast (show 2*M ≤ N by unfold M; omega)
    linarith [(div_lt_iff₀ hp).mp h,mul_le_mul_of_nonneg_left b hη.le]

end Truncated
