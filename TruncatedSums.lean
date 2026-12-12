import Bounds
import Seed819

/-! Erdős problem 819. The only external mathematical input beyond Mathlib
is the finite set existence theorem E819.seed of Discovery Lab, Proposition 2.2.
Neither the external limit theorem nor its all-width argument is imported. -/
noncomputable section
namespace Truncated
open Filter Finset Asymptotics
open scoped Pointwise Topology

/-- The conclusion as a ratio to the real function N/2. -/
def Sharp : Prop :=
  (fun N : ℕ => (best N : ℝ)) ~[atTop] (fun N => (N : ℝ)/2)

/-- Only this lemma depends on the external finite construction. -/
theorem cyclic_input {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) : Supply δ := by
  obtain ⟨L,_,hL,_,_,X,Y,χ,hX,hY,chosen⟩ := E819.seed δ hd hu
  refine ⟨L,hL,X,Y,hX,hY,?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,e,ne⟩ := chosen y hy
  exact ⟨x,hx,z,hz,e,fun h => ne (congrArg χ h)⟩

/-- An elementary convergence criterion in doubled units. -/
theorem sharp_of_lower
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (1-ε)*N ≤ 2*(best N:ℝ)) :
    Sharp := by
  unfold Sharp
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · apply tendsto_order.mpr
    constructor
    · intro b hb
      have hd : 0 < (1-b)/2 := by linarith
      filter_upwards [hl _ hd, eventually_gt_atTop 0] with N hN hp
      have hn : 0 < (N:ℝ) := by exact_mod_cast hp
      change b < (best N:ℝ)/((N:ℝ)/2)
      apply (lt_div_iff₀ (by positivity : 0 < (N:ℝ)/2)).mpr
      nlinarith [mul_pos (sub_pos.mpr hb) hn]
    · intro b hb
      have hd : 0 < (b-1)/2 := by linarith
      filter_upwards [sqrt_budget hd, eventually_gt_atTop 0] with N hN hp
      have hn : 0 < (N:ℝ) := by exact_mod_cast hp
      have up : 2*(best N:ℝ) ≤ (N:ℝ)+N.sqrt := by exact_mod_cast upper N
      change (best N:ℝ)/((N:ℝ)/2) < b
      apply (div_lt_iff₀ (by positivity : 0 < (N:ℝ)/2)).mpr
      nlinarith [mul_pos (sub_pos.mpr hb) hn,hN.2]
  · filter_upwards [eventually_gt_atTop 0] with N hp
    change (N:ℝ)/2 ≠ 0
    positivity

/-- The two-cell construction in the paper gives this sufficient condition.
This implication is proved separately. No unproved instance is assumed in erdos_819. -/
theorem from_oversized
    (hs : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      S ⊆ Icc 1 (N/2) ∧ N.sqrt ≤ S.card ∧ (loss S:ℝ) ≤ η*N) :
    Sharp := by
  apply sharp_of_lower
  intro ε he
  have hd : 0 < ε/2 := by linarith
  filter_upwards [hs _ hd,sqrt_budget hd] with N h hN
  obtain ⟨S,hS,hk,hD⟩ := h
  have hthin : (N.sqrt:ℝ)*((N.sqrt:ℝ)+1) ≤ 2*(best N:ℝ)+(loss S:ℝ) := by
    exact_mod_cast (show N.sqrt*(N.sqrt+1) ≤ _ from thin hS hk)
  nlinarith [hN.1,Nat.cast_nonneg (α := ℝ) N.sqrt]

/-- A complete unconditional proof via the progression construction. -/
theorem optimal : Sharp := by
  apply sharp_of_lower
  intro ε hε
  let δ := min (1/2 : ℝ) (ε/132)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hu : δ ≤ 1/2 := min_le_left _ _
  have small : δ ≤ ε/132 := min_le_right _ _
  filter_upwards [lower hd hu (cyclic_input hd hu)] with N hN
  exact (mul_le_mul_of_nonneg_right (by linarith : 1-ε ≤ 1-132*δ)
    (Nat.cast_nonneg N)).trans hN

/-- The expression under the supremum uses natural numbers, the exact
integer square root, and a pointwise sumset with the diagonal included. -/
theorem erdos_819 :
    (fun N : ℕ =>
      (((Finset.powersetCard (Nat.sqrt N) (Finset.Icc 1 N)).sup
        (fun A => ((A+A) ∩ Finset.Icc 1 N).card) : ℕ) : ℝ))
        ~[atTop] (fun N => (N:ℝ)/2) := optimal

theorem limit_half : Tendsto (fun N : ℕ => (best N:ℝ)/(N:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have h : Tendsto (fun N : ℕ => (best N:ℝ)/((N:ℝ)/2)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp optimal
    filter_upwards [eventually_gt_atTop 0] with N hp
    change (N:ℝ)/2 ≠ 0
    positivity
  have hh := h.div_const 2
  refine hh.congr' (Eventually.of_forall ?_)
  intro N
  change (best N:ℝ)/((N:ℝ)/2)/2 = (best N:ℝ)/(N:ℝ)
  rw [div_div_eq_mul_div,div_right_comm,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Truncated
