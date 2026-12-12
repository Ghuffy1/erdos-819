import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-! Distinct two-term sums. A deficit counts twice the lost unordered pairs,
including the diagonal. All intervals are intervals in the naturals. -/
namespace Truncated
open Finset
open scoped Pointwise

def score (N : ℕ) (A : Finset ℕ) : ℕ := ((A + A) ∩ Icc 1 N).card
def best (N : ℕ) : ℕ := (powersetCard (Nat.sqrt N) (Icc 1 N)).sup (score N)
def pairs (s : ℕ) : ℕ := s * (s + 1)
def loss (S : Finset ℕ) : ℕ := pairs S.card - 2 * (S+S).card

theorem attained (N : ℕ) : ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ A.card = Nat.sqrt N ∧
    best N = score N A ∧ ∀ B : Finset ℕ, B ⊆ Icc 1 N → B.card = Nat.sqrt N →
    score N B ≤ score N A := by
  have h : (powersetCard N.sqrt (Icc 1 N)).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using Nat.sqrt_le_self N)
  obtain ⟨A,ha,e⟩ := exists_mem_eq_sup _ h (score N)
  obtain ⟨s,c⟩ := mem_powersetCard.mp ha
  refine ⟨A,s,c,e,fun B hb k => ?_⟩
  rw [← e]
  exact Finset.le_sup (f := score N) (mem_powersetCard.mpr ⟨hb,k⟩)

/-- A new element creates at most one sum per partner in the enlarged set. -/
private theorem step (S : Finset ℕ) (x : ℕ) (hx : x ∉ S) :
    2 * (insert x S + insert x S).card + pairs S.card ≤
    2 * (S+S).card + pairs (insert x S).card := by
  have h : insert x S + insert x S ⊆ (S+S) ∪ (insert x S).image (x + ·) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_union_right _ (mem_image_of_mem _ hb)
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_union_right _ (mem_image.mpr ⟨a,ha,add_comm _ _⟩)
    exact mem_union_left _ (Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩)
  have bound := (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))
  unfold pairs
  rw [card_insert_of_not_mem hx] at bound ⊢
  nlinarith

theorem compare {A S : Finset ℕ} (h : A ⊆ S) :
    2 * (S+S).card + pairs A.card ≤ 2 * (A+A).card + pairs S.card := by
  suffices ∀ T : Finset ℕ, 2 * ((A ∪ T) + (A ∪ T)).card + pairs A.card ≤
      2 * (A+A).card + pairs (A ∪ T).card by
    simpa only [union_eq_right.mpr h] using this S
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T _ ih =>
    simp only [union_insert]
    by_cases hx : x ∈ A ∪ T
    · rwa [insert_eq_of_mem hx]
    have hs := step (A ∪ T) x hx
    omega

theorem pairs_bound (A : Finset ℕ) : 2 * (A+A).card ≤ pairs A.card := by
  simpa [pairs] using compare (empty_subset A)

theorem loss_mono {A S : Finset ℕ} (h : A ⊆ S) : loss A ≤ loss S := by
  have := compare h
  unfold loss
  omega

theorem upper (N : ℕ) : 2 * best N ≤ N + N.sqrt := by
  obtain ⟨A,_,hk,e,_⟩ := attained N
  rw [e]
  have hs : score N A ≤ (A+A).card := card_le_card inter_subset_left
  have := pairs_bound A
  rw [hk,pairs] at this
  nlinarith [Nat.sqrt_le N]

private theorem feasible {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 (N/2))
    (hc : S.card ≤ N.sqrt) : (S+S).card ≤ best N := by
  have sub : S ⊆ Icc 1 N := by
    intro x hx
    have := mem_Icc.mp (hs hx)
    exact mem_Icc.mpr (by omega)
  have enough : N.sqrt ≤ (Icc 1 N).card := by simpa using Nat.sqrt_le_self N
  obtain ⟨A,sa,an,ak⟩ := exists_subsuperset_card_eq sub hc enough
  refine le_trans ?_ (Finset.le_sup (f := score N) (mem_powersetCard.mpr ⟨an,ak⟩))
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
  have ix := mem_Icc.mp (hs hx)
  have iy := mem_Icc.mp (hs hy)
  exact mem_inter.mpr ⟨Finset.mem_add.mpr ⟨x,sa hx,y,sa hy,rfl⟩,mem_Icc.mpr (by omega)⟩

theorem thin {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 (N/2)) (hk : N.sqrt ≤ S.card) :
    pairs N.sqrt ≤ 2 * best N + loss S := by
  obtain ⟨A,_,ha,hk'⟩ := exists_subsuperset_card_eq (empty_subset S)
    (show (∅ : Finset ℕ).card ≤ N.sqrt by simp) hk
  have hm := loss_mono ha
  have hm' := feasible (ha.trans hs) hk'.le
  unfold loss at hm ⊢
  rw [hk'] at hm
  omega

/-- A convenient estimate if a construction misses its size budget on either side. -/
theorem transfer {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 (N/2)) :
    2 * (S+S).card ≤ 2 * best N + 2 * (S.card ^ 2 - N.sqrt ^ 2) := by
  rcases le_total S.card N.sqrt with h | h
  · have := feasible hs h
    omega
  have h₁ := thin hs h
  have h₂ := pairs_bound S
  unfold loss at h₁
  rw [← Nat.add_sub_assoc h₂] at h₁
  have aux : S.card + N.sqrt ^ 2 ≤ N.sqrt + S.card ^ 2 := by
    rcases h.eq_or_lt with e | e
    · rw [e]
    nlinarith [Nat.mul_le_mul_right (S.card + N.sqrt) (Nat.succ_le_of_lt e)]
  unfold pairs at *
  rw [Nat.mul_add,Nat.mul_one] at h₁
  rw [Nat.mul_add,Nat.mul_one] at h₂
  rw [Nat.mul_add S.card,Nat.mul_one] at h₁
  rw [sq,sq] at aux ⊢
  omega

end Truncated
