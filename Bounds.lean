import Progressions
import Mathlib.Data.Real.Sqrt

/-! Passing from a fixed finite cyclic set to all sufficiently large N.
The enlargement uses ordinary arithmetic progressions with different strides. -/
noncomputable section
namespace Truncated
open Filter Finset
open scoped Pointwise Topology

/-- Only distinctness of the two summands is required at a retained residue. -/
def Supply (δ : ℝ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∃ X Y : Finset (ZMod L),
    (X.card : ℝ) ≤ (1+δ)^3 * Real.sqrt (2*L) ∧
    (1-δ)^2 * L ≤ (Y.card : ℝ) ∧
    ∀ y ∈ Y, ∃ a ∈ X, ∃ b ∈ X, a+b=y ∧ a ≠ b

/-- Choose the last progression block that fits. The next scale differs from
the shortest step of this block by a fixed amount independent of N. -/
theorem bracket {L : ℕ} (hL : 0 < L) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, 2*L*stride L j L ^ 2 ≤ N ∧
      (N : ℝ) ≤ 2 * L * ((1+δ) * stride L j 0)^2 := by
  let B := fun j => 2 * L * stride L j L ^ 2
  have hD := Nat.factorial_pos L
  have growth (j : ℕ) : j ≤ stride L j 0 := by
    unfold stride
    rw [Nat.add_zero]
    have := Nat.le_mul_of_pos_left j hD
    omega
  obtain ⟨J,hJ⟩ := exists_nat_gt (((L.factorial : ℝ)*(1+L))/δ)
  filter_upwards [eventually_ge_atTop (B J)] with N hN
  have ex : ∃ t : ℕ, J ≤ t ∧ N < B t := by
    let t := N+J+1
    have ht : t ≤ stride L t L := (growth t).trans (stride_mono L t (Nat.zero_le _))
    have h₂ : t ≤ B t := ht.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*L)))
    exact ⟨t,by unfold t; omega,lt_of_lt_of_le (by unfold t; omega) h₂⟩
  let t := Nat.find ex
  have spec : J ≤ t ∧ N < B t := Nat.find_spec ex
  have ne : t ≠ J := by
    intro h
    have := spec.2
    rw [h] at this
    omega
  let j := t-1
  have hj : J ≤ j := by unfold j; omega
  have jt : j+1=t := by unfold j; omega
  have fit : B j ≤ N := le_of_not_gt fun h =>
    Nat.find_min ex (show j < t by omega) ⟨hj,h⟩
  have cover : N < B (j+1) := by rw [jt]; exact spec.2
  have err := (div_lt_iff₀ hd).mp (hJ.trans_le
    (Nat.cast_le.mpr (hj.trans (growth j))))
  have step : (stride L (j+1) L : ℝ) ≤ (1+δ) * stride L j 0 := by
    rw [show stride L (j+1) L = stride L j 0 + L.factorial*(1+L) by
      unfold stride; ring]
    push_cast
    linarith
  refine ⟨j,fit,?_⟩
  calc
    _ ≤ 2 * (L:ℝ) * (stride L (j+1) L : ℝ)^2 := by
      unfold B at cover
      exact_mod_cast cover.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step _)
      (by positivity)

/-- The floor in the prescribed size affects the squared budget by o(N). -/
theorem sqrt_budget {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1-δ)*N ≤ (N.sqrt : ℝ)^2 ∧ (N.sqrt : ℝ) ≤ δ*N := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3/δ)
  filter_upwards [eventually_ge_atTop (K^2)] with N hN
  have small := (div_lt_iff₀ hd).mp (hK.trans_le
    (Nat.cast_le.mpr (Nat.le_sqrt'.mpr hN)))
  have low : (N.sqrt : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have big : (1 : ℝ) ≤ N.sqrt := by
    have : N.sqrt ≠ 0 := by
      intro h
      rw [h,Nat.cast_zero,zero_mul] at small
      linarith
    exact_mod_cast (show 1 ≤ N.sqrt by omega)
  have high : (N:ℝ) < ((N.sqrt : ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' N
  have s := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α := ℝ) N.sqrt)
  have u := mul_le_mul_of_nonneg_left low hd.le
  constructor <;> nlinarith

private theorem sixth_power {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (1+δ)^6 ≤ 1+63*δ := by
  have h (n : ℕ) : (1+δ)^n ≤ 1+(2^n-1)*δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0 : ℝ) ≤ 2^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      rw [pow_succ,pow_succ]
      apply (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+δ by linarith)).trans
      nlinarith [mul_nonneg hn (mul_nonneg hd (sub_nonneg.mpr hu))]
  convert h 6 using 1
  ring

/-- An all-width estimate with a deliberately nonoptimal absolute constant. -/
theorem lower {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (input : Supply δ) :
    ∀ᶠ N : ℕ in atTop, (1-132*δ)*N ≤ 2*(best N:ℝ) := by
  obtain ⟨L,hL,X,Y,hX,hY,pr⟩ := input
  letI : NeZero L := ⟨hL.ne'⟩
  filter_upwards [bracket hL hd, sqrt_budget hd] with N hN hs
  obtain ⟨j,hfit,hnext⟩ := hN
  obtain ⟨S,hsub,size,mass⟩ := lift_progressions j X Y pr
  have incl : S ⊆ Icc 1 (N/2) := by
    intro x hx
    have := mem_Icc.mp (hsub hx)
    rw [mul_assoc] at hfit
    exact mem_Icc.mpr (by omega)
  let p := stride L j 0
  have fit : 2*(L:ℝ)*(p:ℝ)^2 ≤ N := by
    have hn : 2*L*p^2 ≤ N := (Nat.mul_le_mul_left (2*L)
      (Nat.pow_le_pow_left (stride_mono L j (Nat.zero_le L)) 2)).trans hfit
    exact_mod_cast hn
  have scost : (S.card : ℝ)^2 ≤ (1+63*δ)*N := by
    have sx : (S.card : ℝ) ≤ (X.card : ℝ)*p := by exact_mod_cast size
    calc
      _ ≤ ((1+δ)^3 * Real.sqrt (2*L) * p)^2 :=
        pow_le_pow_left₀ (by positivity)
          (sx.trans (mul_le_mul_of_nonneg_right hX (by positivity))) _
      _ = (1+δ)^6 * (2*L*(p:ℝ)^2) := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
        ring
      _ ≤ _ := mul_le_mul (sixth_power hd.le (by linarith)) fit
        (by positivity) (by positivity)
  have sexcess : ((S.card^2-N.sqrt^2:ℕ) : ℝ) ≤ 64*δ*N := by
    by_cases h : N.sqrt^2 ≤ S.card^2
    · rw [Nat.cast_sub h,Nat.cast_pow,Nat.cast_pow]
      linarith [hs.1]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
      positivity
  have hm : (1-4*δ)*N ≤ 2*((S+S).card:ℝ) := by
    have four : 1-4*δ ≤ (1-δ)^4 := by
      have e := one_add_mul_le_pow (show -2 ≤ -δ by linarith) 4
      norm_num [← sub_eq_add_neg] at e
      linarith
    have hd' : 0 ≤ 1-δ := by linarith
    have fac : ((1-δ)*(1+δ))^2 ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
    calc
      _ ≤ (1-δ)^4 * N := mul_le_mul_of_nonneg_right four (by positivity)
      _ ≤ (1-δ)^4 * (2*L*((1+δ)*(p:ℝ))^2) :=
        mul_le_mul_of_nonneg_left hnext (by positivity)
      _ = ((1-δ)*(1+δ))^2 * (2*((1-δ)^2*L)*(p:ℝ)^2) := by ring
      _ ≤ 2*((1-δ)^2*L)*(p:ℝ)^2 := mul_le_of_le_one_left (by positivity) fac
      _ ≤ 2*(Y.card * (p:ℝ)^2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY (by positivity))
          (by norm_num)
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left 2 mass
  have tr : 2*((S+S).card : ℝ) ≤ 2*(best N:ℝ) + 2*((S.card^2-N.sqrt^2:ℕ):ℝ) := by
    exact_mod_cast transfer incl
  linarith

end Truncated
