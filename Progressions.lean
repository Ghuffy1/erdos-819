import Deficit
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! A lift from restricted cyclic sums to ordinary sums of progressions.
Only the low digit is read modulo L. No coprimality with L is needed. -/
namespace Truncated
open Finset
open scoped Pointwise

def stride (L j i : ℕ) := 1 + L.factorial * (j + i)

theorem stride_pos (L j i : ℕ) : 0 < stride L j i := by unfold stride; omega

theorem stride_mono (L j : ℕ) {i r : ℕ} (h : i ≤ r) : stride L j i ≤ stride L j r :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)) _

private theorem stride_coprime_lt {L j i r : ℕ} (hlt : i < r) (hr : r ≤ L) :
    Nat.Coprime (stride L j i) (stride L j r) := by
  apply Nat.coprime_of_dvd
  intro q hq hi hr'
  have primeTo : Nat.Coprime q L.factorial :=
    Nat.Coprime.of_dvd_left hi (by
      unfold stride
      rw [Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left _)
  have split : stride L j r = stride L j i + L.factorial * (r-i) := by
    unfold stride
    rw [add_assoc,← Nat.mul_add,add_assoc,Nat.add_sub_of_le hlt.le]
  rw [split] at hr'
  have hdiv := primeTo.dvd_of_dvd_mul_left ((Nat.dvd_add_right hi).mp hr')
  exact hq.ne_one (primeTo.eq_one_of_dvd
    (hdiv.trans (Nat.dvd_factorial (by omega) (by omega))))

theorem stride_coprime {L j i r : ℕ} (hi : i < L) (hr : r < L) (hne : i ≠ r) :
    Nat.Coprime (stride L j i) (stride L j r) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact stride_coprime_lt h hr.le
  · exact (stride_coprime_lt h hi.le).symm

private theorem first_index {a b u v w t : ℕ} (cop : Nat.Coprime a b)
    (hu : u < b) (eq : a*u+b*v = a*w+b*t) : u ≤ w := by
  have h : b ∣ a*u-a*w := by
    by_cases hle : a*u ≤ a*w
    · rw [Nat.sub_eq_zero_of_le hle]
      exact dvd_zero _
    rw [show a*u-a*w = b*t-b*v by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  rw [← Nat.mul_sub_left_distrib] at h
  have := Nat.eq_zero_of_dvd_of_lt (cop.symm.dvd_of_dvd_mul_left h) (by omega)
  omega

theorem decode {a b u v w t : ℕ} (cop : Nat.Coprime a b)
    (hu : u < b) (hw : w < b) (eq : a*u+b*v = a*w+b*t) : u = w ∧ v = t := by
  have e := le_antisymm (first_index cop hu eq) (first_index cop hw eq.symm)
  subst w
  exact ⟨rfl, Nat.mul_left_cancel (by omega) (Nat.add_left_cancel eq)⟩

/-- Every selected residue sum gives p² different ordinary sums.
The same set of progression points works for all selected residues. -/
theorem lift_progressions {L : ℕ} [NeZero L] (j : ℕ) (X Y : Finset (ZMod L))
    (reprs : ∀ y ∈ Y, ∃ a ∈ X, ∃ b ∈ X, a + b = y ∧ a ≠ b) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 (L * (stride L j L)^2) ∧
      S.card ≤ X.card * stride L j 0 ∧
      Y.card * (stride L j 0)^2 ≤ (S+S).card := by
  classical
  let p := stride L j 0
  let D := stride L j L
  have hL := NeZero.pos L
  let point := fun (x : ZMod L) (u : ℕ) => 1 + x.val + L * (stride L j x.val * u)
  let S := (X ×ˢ range p).image (fun z => point z.1 z.2)
  refine ⟨S,?_,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,u⟩,hm,rfl⟩ := mem_image.mp hz
    have hu := mem_range.mp (mem_product.mp hm).2
    have hu' : u < D := hu.trans_le (stride_mono L j (Nat.zero_le _))
    have hd : stride L j x.val ≤ D := stride_mono L j x.val_lt.le
    have hb : stride L j x.val * u < D^2 := by
      rw [sq]
      exact (Nat.mul_le_mul_right _ hd).trans_lt
        (Nat.mul_lt_mul_of_pos_left hu' (stride_pos ..))
    have top := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at top
    have := x.val_lt
    apply mem_Icc.mpr
    dsimp [point,D] at *
    omega
  · apply card_image_le.trans
    rw [card_product,card_range]
  · choose a ha b hb pair using (fun y : ↥Y => reprs y.val y.property)
    let encode := fun z : ↥Y × ℕ × ℕ => point (a z.1) z.2.1 + point (b z.1) z.2.2
    have residue (y : ↥Y) (u v : ℕ) :
        (encode (y,u,v) : ZMod L) = 2 + y.val := by
      dsimp [encode,point]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,ZMod.natCast_self,
        zero_mul,add_zero,ZMod.natCast_zmod_val]
      rw [← (pair y).1]
      ring
    have himage (x : ZMod L) (hx : x ∈ X) (u : ℕ) (hu : u ∈ range p) :
        point x u ∈ S := mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩
    have bound : ((univ : Finset ↥Y) ×ˢ (range p ×ˢ range p)).card ≤ (S+S).card := by
      apply card_le_card_of_injOn encode
      · rintro ⟨y,u,v⟩ h
        obtain ⟨hu,hv⟩ := mem_product.mp (mem_product.mp h).2
        exact Finset.mem_add.mpr ⟨_,himage _ (ha y) u hu,_,himage _ (hb y) v hv,rfl⟩
      · rintro ⟨y,u,v⟩ h ⟨z,w,t⟩ h' he
        have same : y = z := by
          apply Subtype.ext
          apply add_left_cancel (a := (2 : ZMod L))
          rw [← residue y u v,← residue z w t,he]
        subst z
        have hu := mem_range.mp (mem_product.mp (mem_product.mp h).2).1
        have hw := mem_range.mp (mem_product.mp (mem_product.mp h').2).1
        have hn : (a y).val ≠ (b y).val := fun e => (pair y).2 (ZMod.val_injective L e)
        have cop := stride_coprime (j := j) (a y).val_lt (b y).val_lt hn
        have lo : p ≤ stride L j (b y).val := stride_mono L j (Nat.zero_le _)
        have key : stride L j (a y).val * u + stride L j (b y).val * v =
            stride L j (a y).val * w + stride L j (b y).val * t := by
          apply Nat.mul_left_cancel hL
          rw [Nat.mul_add,Nat.mul_add L (_ * w)]
          dsimp [encode,point] at he
          omega
        obtain ⟨rfl,rfl⟩ := decode cop (hu.trans_le lo) (hw.trans_le lo) key
        rfl
    simpa only [card_product,card_range,card_univ,Fintype.card_coe,sq,p] using bound
end Truncated
