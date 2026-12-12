import Base
import Mathlib.Data.Nat.Prime.Infinite

/-! Deterministic replication of the public phase law of
GPT Astra / Discovery Lab, A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0 (ROCore.UniversalLaw).
The scale B controls the number of copies before rounding.
The two ends of each ordered pair carry their own copy indices. -/

noncomputable section
namespace E819
open Finset ROCore.PhaseTable

private theorem replication_parameters (M : ℕ) (hM : 0 < M) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ (q : ℕ) (B : ℝ), M < q ∧ q.Prime ∧ 0 ≤ B ∧
      B + M ≤ (1+δ) * q * Real.sqrt (2*M) ∧
      ((q:ℝ)^2+1) * (2*M) ≤ B^2 * (1-δ/4) := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (4*M/δ)
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes (max Q (M+1))
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm' : M < q := by omega
  have hq' : (1:ℝ) ≤ q := hm.trans (by exact_mod_cast hm'.le)
  have ht : 4 * M ≤ δ * (q:ℝ) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp (hQ.le.trans (by exact_mod_cast (le_max_left ..).trans hq))
  have hroot : 1 ≤ Real.sqrt (2*M) := Real.one_le_sqrt.mpr (by linarith)
  refine ⟨q,(1+δ/2)*q*Real.sqrt (2*M),hm',prime,by positivity,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left hroot (show 0 ≤ δ * q by positivity)
    linarith
  have hslack : 1 ≤ δ/4 * (q:ℝ)^2 := by
    have := mul_le_mul_of_nonneg_left hq' (show 0 ≤ δ * q by positivity)
    linarith
  have hcoef : 1 + δ/4 ≤ (1+δ/2)^2 * (1-δ/4) := by
    have h : 0 ≤ δ * (8 - δ^2) :=
      mul_nonneg hd.le (by nlinarith only [hd,hd'])
    linarith only [h]
  calc
    _ ≤ ((1+δ/4)*(q:ℝ)^2) * (2*M) :=
      mul_le_mul_of_nonneg_right (by linarith only [hslack]) (by positivity)
    _ ≤ ((1+δ/2)^2*(1-δ/4)*(q:ℝ)^2) * (2*M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_pow (_ * _) (Real.sqrt _),Real.sq_sqrt (by positivity)]
      ring

/-- There are no copies with a zero weight, and rounding up each weight costs
at most one additional copy per public color. -/
private theorem replicate_count {M : ℕ} [NeZero M] (law : CyclicLaw M)
    (B : ℝ) (hB : 0 ≤ B) (n : ZMod M → ℕ)
    (hn : ∀ a, n a = ⌈B * (law.weight a : ℝ)⌉₊) :
    (Fintype.card (Σ a, Fin (n a)) : ℝ) ≤ B + M := by
  have hnorm : ∑ x, (law.weight x : ℝ) = 1 := by
    rw [← Rat.cast_sum,law.normalized,Rat.cast_one]
  simp only [Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
  calc
    _ ≤ ∑ a, (B * (law.weight a : ℝ) + 1) := by
      apply sum_le_sum
      intro a _
      rw [hn]
      exact (Nat.ceil_lt_add_one (mul_nonneg hB (by exact_mod_cast law.nonnegative a))).le
    _ = B + M := by
      rw [sum_add_distrib,← mul_sum,hnorm]
      simp [ZMod.card]

private theorem replicate_supply {M q : ℕ} [NeZero M] (law : CyclicLaw M)
    {δ B : ℝ} (hB : 0 ≤ B) (n : ZMod M → ℕ)
    (hn : ∀ a, B * (law.weight a : ℝ) ≤ n a)
    (hs : ((q:ℝ)^2+1) * (2*M) ≤ B^2 * (1-δ/4))
    (t : ZMod M) (ht : (1-δ/4)/2 ≤ (law.oriented t : ℝ))
    (R : Finset (ZMod M))
    (hR : ∀ a, a ∈ R ↔ law.edge a (t-a) ∧ law.select t a ∧ ¬law.select t (t-a)) :
    q^2+1 ≤ ∑ a ∈ R, n a * n (t-a) := by
  classical
  have hor : law.oriented t = M * ∑ a ∈ R, law.weight a * law.weight (t-a) := by
    have heq : R = univ.filter (fun a =>
        law.edge a (t-a) ∧ law.select t a ∧ ¬law.select t (t-a)) := by
      ext a
      simp only [hR,mem_filter,mem_univ,true_and]
    rw [heq,sum_filter]
    rfl
  rw [hor,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sum] at ht
  let W := ∑ a ∈ R, (law.weight a : ℝ) * (law.weight (t-a) : ℝ)
  have hW : 1 - δ/4 ≤ W * (2*M) := by
    simp only [Rat.cast_mul] at ht
    dsimp only [W]
    linarith only [ht]
  have hm : 0 < M := NeZero.pos M
  have hl : (q:ℝ)^2+1 ≤ B^2 * W := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)*M by positivity)
    rw [mul_assoc (B^2)]
    exact hs.trans (mul_le_mul_of_nonneg_left hW (sq_nonneg B))
  have hr : B^2 * W ≤ ∑ a ∈ R, (n a : ℝ) * n (t-a) := by
    dsimp only [W]
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    calc
      _ = (B * (law.weight a : ℝ)) * (B * (law.weight (t-a) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul (hn a) (hn (t-a))
        (mul_nonneg hB (by exact_mod_cast law.nonnegative (t-a))) (Nat.cast_nonneg _)
  exact_mod_cast hl.trans hr

/-- Encode an ordered copy pair by its public left color and both local indices. -/
private theorem choose_copies {M k : ℕ} (n : ZMod M → ℕ)
    (t : ZMod M) (R : Finset (ZMod M))
    (hk : k ≤ ∑ a ∈ R, n a * n (t-a)) :
    ∃ l r : Fin k → (Σ a, Fin (n a)), Function.Injective (fun i => (l i,r i)) ∧
      ∀ i, (l i).1 ∈ R ∧ (r i).1 = t - (l i).1 := by
  classical
  let P := Σ a : R, Fin (n a) × Fin (n (t-a))
  have hP : Fintype.card (Fin k) ≤ Fintype.card P := by
    simp only [P,Fintype.card_fin,Fintype.card_sigma,Fintype.card_prod]
    rw [sum_coe_sort R (fun a => n a * n (t-a))]
    exact hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hP
  let L : P → (Σ a, Fin (n a)) := fun u => ⟨u.1,u.2.1⟩
  let U : P → (Σ a, Fin (n a)) := fun u => ⟨t-u.1,u.2.2⟩
  have h : Function.Injective (fun u => (L u,U u)) := by
    rintro ⟨⟨a,ha⟩,i,j⟩ ⟨⟨b,hb⟩,i',j'⟩ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    have h₃ : a = b := congrArg Sigma.fst h₁
    subst b
    have h₄ : i = i' := eq_of_heq (Sigma.mk.inj h₁).2
    have h₅ : j = j' := eq_of_heq (Sigma.mk.inj h₂).2
    subst i'
    subst j'
    rfl
  exact ⟨L ∘ e,U ∘ e,h.comp e.injective,fun i => ⟨(e i).1.property,rfl⟩⟩

/-- The same coloring and the same family of independent sets serve all phases.
The ordered pairs are fixed for a phase before choosing the second coordinate. -/
theorem split_phase {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ M q C : ℕ, 0 < M ∧ M < q ∧ q.Prime ∧ (C:ℝ) ≤ (1+δ) * q * Real.sqrt (2*M) ∧
      ∃ (ρ : Fin C → ZMod M) (I : ZMod M → Set (ZMod M))
        (l r : ZMod M → Fin (q^2+1) → Fin C),
        (∀ t, Function.Injective (fun i => (l t i,r t i))) ∧
        ∀ t i, ρ (l t i) + ρ (r t i) = t ∧ ρ (l t i) ∈ I t ∧
          ∀ b, ρ (l t i) ∈ I b → ρ (r t i) ∉ I b := by
  classical
  obtain ⟨M,inst,law,hphase⟩ := universal_oriented_phase (δ/4) (by positivity)
  have hm : 0 < M := NeZero.pos M
  obtain ⟨q,B,hq,hprime,hB,cost,supply⟩ := replication_parameters M hm hd hd'
  let n := fun a => ⌈B * (law.weight a : ℝ)⌉₊
  let V := Σ a, Fin (n a)
  let e := Fintype.equivFin V
  let R := fun t => univ.filter (fun a =>
    law.edge a (t-a) ∧ law.select t a ∧ ¬law.select t (t-a))
  have hR (t a) : a ∈ R t ↔ law.edge a (t-a) ∧ law.select t a ∧ ¬law.select t (t-a) :=
    by simp only [R,mem_filter,mem_univ,true_and]
  have hk (t) := replicate_supply law hB n (fun _ => Nat.le_ceil _) supply t (hphase t)
    (R t) (hR t)
  choose L U hinj hpair using fun t => choose_copies n t (R t) (hk t)
  refine ⟨M,q,Fintype.card V,hm,hq,hprime,
    (replicate_count law B hB n (fun _ => rfl)).trans cost,
    fun i => (e.symm i).1,fun t => {a | law.select t a},
    fun t i => e (L t i),fun t i => e (U t i),?_,?_⟩
  · intro t i j h
    exact hinj t (Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h)))
  intro t i
  obtain ⟨hL,hU⟩ := hpair t i
  obtain ⟨he,hsel,_⟩ := (hR t _).mp hL
  simp only [Equiv.symm_apply_apply,Set.mem_setOf_eq,hU]
  exact ⟨by abel,hsel,fun b hx hy => law.independent b _ _ hx hy he⟩

end E819
