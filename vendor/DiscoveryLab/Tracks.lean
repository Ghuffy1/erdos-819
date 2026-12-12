import Base

/- Long tracks for the two uses of the cyclic construction in Sections 3 and 5.
   The full tracks are the original color sets of A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0
   (GPT Astra / Discovery Lab, lean/ROCore/DigitFamily.lean, Apache 2.0).
   We restrict their main segments for the first use only. -/
noncomputable section
namespace E819
open Finset RO0001.DigitFamily ROCore.Cyclic
open scoped Pointwise

private theorem full_card (k h i : ℕ) :
    (color k h i).card ≤ p k h + k.factorial := by
  apply card_image_le.trans
  simpa using long_card_le (p := (p k h : ℤ)) (D := (k.factorial : ℤ)) (a := -(i : ℤ)*h)

private theorem full_pair {k h i j : ℕ} (hh : 1 < h) (hi : i ≤ k)
    (hj : j ≤ k) (hne : i ≠ j) (z : ZMod (modulus k h)) :
    z ∈ color k h i + color k h j := by
  rcases lt_or_gt_of_ne hne with lt | gt
  · rw [add_comm]
    exact Finset.mem_add.mpr (pair_cover k h j i hh lt hj z)
  · exact Finset.mem_add.mpr (pair_cover k h i j hh gt hi z)

/-- The last amplification uses the complete tracks, with no disjointness requirement. -/
theorem full_tracks (M h : ℕ) (hh : 1 < h) :
    let p := 1 + M.factorial*h
    ∃ U : Fin M → Finset (ZMod (p^2)), (∀ i, (U i).card ≤ p + M.factorial) ∧
      ∀ i j, i ≠ j → ∀ z, z ∈ U i + U j := by
  dsimp only
  rw [pow_two]
  refine ⟨fun i => color M h i, fun i => full_card M h i, ?_⟩
  intro i j ne
  exact full_pair hh i.isLt.le j.isLt.le (fun e => ne (Fin.ext e))

private def track (k h i : ℕ) : Finset (ZMod (modulus k h)) :=
  (Ico 1 (p k h : ℤ)).image
    (fun x => (point (p k h) (-(i : ℤ)*h) x 0 : ZMod (modulus k h)))

private theorem track_card (k h i : ℕ) : (track k h i).card ≤ p k h := by
  apply card_image_le.trans
  rw [Int.card_Ico]
  omega

private theorem discard_card (k h i : ℕ) :
    (color k h i \ track k h i).card ≤ k.factorial + 1 := by
  let P := (p k h : ℤ)
  let a := -(i : ℤ)*h
  let extra := (Ico (P - k.factorial) P).image
    (fun x => (point P a x (-1) : ZMod (modulus k h)))
  have incl : color k h i \ track k h i ⊆ insert 0 extra := by
    intro z hz
    obtain ⟨hz,hout⟩ := mem_sdiff.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hu with low | high
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp low
      obtain ⟨hx₀,hx₁⟩ := mem_Ico.mp hx
      by_cases zero : x = 0
      · simp [zero, point]
      · exact (hout (mem_image.mpr ⟨x,mem_Ico.mpr ⟨by omega,hx₁⟩,rfl⟩)).elim
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp high
      exact mem_insert_of_mem (mem_image.mpr ⟨x,hx,rfl⟩)
  refine (card_le_card incl).trans ((card_insert_le ..).trans (Nat.add_le_add_right ?_ 1))
  apply card_image_le.trans
  simp [Int.card_Ico]

/-- For ordered slopes the difference has an explicit inverse, even when p is composite. -/
private theorem track_ordered {k h i j : ℕ} (hh : 1 < h) (hji : j < i) (hik : i ≤ k) :
    Disjoint (track k h i) (track k h j) := by
  let P := (p k h : ℤ)
  have hP : 0 < P := by unfold P p; positivity
  have hD : (k.factorial : ℤ) ≤ P := by
    unfold P p
    exact_mod_cast (show k.factorial ≤ 1 + k.factorial*h by
      have := Nat.le_mul_of_pos_right k.factorial (show 0 < h by omega)
      omega)
  obtain ⟨d,hd⟩ := Nat.dvd_factorial (show 0 < i-j by omega) (show i-j ≤ k by omega)
  have fac : ((i:ℤ)-j)*d = k.factorial := by
    rw [← Nat.cast_sub hji.le]
    exact_mod_cast hd.symm
  have inv : (-(i:ℤ)*h - -(j:ℤ)*h)*d ≡ 1 [ZMOD P] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1,?_⟩
    unfold P p
    push_cast
    linear_combination (h:ℤ)*fac
  have bounds (a x : ℤ) (hx : x ∈ Ico 1 P) :
      0 ≤ point P a x 0 ∧ point P a x 0 < P*P := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    apply long_in_aperture hP hD
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_Ico.mpr ⟨by omega,hi⟩,rfl⟩)
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,e⟩ := mem_image.mp hz'
  have eq := (ZMod.intCast_eq_intCast_iff' ..).mp e.symm
  have bx := bounds (-(i:ℤ)*h) x hx
  have by' := bounds (-(j:ℤ)*h) y hy
  rw [show (modulus k h : ℤ) = P*P by simp [modulus,P],
    Int.emod_eq_of_lt bx.1 bx.2, Int.emod_eq_of_lt by'.1 by'.2] at eq
  obtain ⟨hx₀,hx₁⟩ := mem_Ico.mp hx
  obtain ⟨hy₀,hy₁⟩ := mem_Ico.mp hy
  exact main_ne (x := x) (y := y) ⟨by omega,hx₁⟩ ⟨by omega,hy₁⟩ inv eq

private theorem track_loss {k h i j : ℕ} (hh : 1 < h) (hi : i ≤ k)
    (hj : j ≤ k) (hne : i ≠ j) :
    (track k h i + track k h j)ᶜ.card ≤ 4 * (k.factorial + 1) * p k h := by
  let A := color k h i
  let B := color k h j
  let U := track k h i
  let V := track k h j
  have incl : (U+V)ᶜ ⊆ ((A \ U) + B) ∪ (A + (B \ V)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (full_pair hh hi hj hne z)
    by_cases hu : x ∈ U
    · have hv : y ∉ V := fun h => mem_compl.mp hz (Finset.mem_add.mpr ⟨x,hu,y,h,rfl⟩)
      exact mem_union_right _ (Finset.mem_add.mpr ⟨x,hx,y,mem_sdiff.mpr ⟨hy,hv⟩,rfl⟩)
    · exact mem_union_left _ (Finset.mem_add.mpr ⟨x,mem_sdiff.mpr ⟨hx,hu⟩,y,hy,rfl⟩)
  have full (t : ℕ) : (color k h t).card ≤ 2 * p k h := by
    apply (full_card k h t).trans
    unfold p
    have := Nat.le_mul_of_pos_right k.factorial (show 0 < h by omega)
    omega
  refine (card_le_card incl).trans ((card_union_le ..).trans ?_)
  apply (Nat.add_le_add (Finset.card_add_le.trans (Nat.mul_le_mul (discard_card k h i) (full j)))
    (Finset.card_add_le.trans (Nat.mul_le_mul (full i) (discard_card k h j)))).trans
  exact le_of_eq (by ring)

private theorem common_tracks {k h q C : ℕ} (hh : 1 < h) (hC : C ≤ k)
    (δ : ℝ) (budget : (((q^2+1)*(4*(k.factorial+1)) : ℕ) : ℝ) ≤ δ * p k h)
    (l r : Fin (q^2+1) → Fin C) (ne : ∀ i, l i ≠ r i) :
    ∃ Z : Finset (ZMod (modulus k h)), (1-δ)*↑(modulus k h) ≤ (Z.card:ℝ) ∧
      ∀ z ∈ Z, ∀ i, z ∈ track k h (l i) + track k h (r i) := by
  let B := fun i => (track k h (l i) + track k h (r i))ᶜ
  let bad := univ.biUnion B
  refine ⟨badᶜ, ?_, ?_⟩
  · have loss : bad.card ≤ (q^2+1)*(4*(k.factorial+1))*p k h := by
      have h := card_biUnion_le_card_mul univ B (4*(k.factorial+1)*p k h)
        (fun i _ => track_loss hh ((l i).isLt.le.trans hC) ((r i).isLt.le.trans hC)
          (fun e => ne i (Fin.ext e)))
      simpa only [card_univ,Fintype.card_fin,mul_assoc,bad] using h
    have estimate : (bad.card:ℝ) ≤ δ * ↑(modulus k h) := by
      apply (Nat.cast_le.mpr loss).trans
      rw [Nat.cast_mul,modulus,Nat.cast_mul (p k h),← mul_assoc δ]
      exact mul_le_mul_of_nonneg_right budget (by positivity)
    have count : badᶜ.card + bad.card = modulus k h := by
      rw [card_compl_add_card,ZMod.card]
    have count' : (badᶜ.card:ℝ) + bad.card = modulus k h := by exact_mod_cast count
    linarith
  · intro z hz i
    by_contra hbad
    exact mem_compl.mp hz (mem_biUnion.mpr ⟨i,mem_univ _,mem_compl.mpr hbad⟩)

/-- A single system of pairwise disjoint main tracks works for all phases.
    For each list of ordered pairs, every retained address serves the whole list. -/
theorem main_tracks (δ : ℝ) (hδ : 0 < δ) (_hδ' : δ ≤ 1/2) (C M q : ℕ)
    (hM : 0 < M) (hq : 0 < q) :
    ∃ p : ℕ, 0 < p ∧ M.Coprime p ∧ q.Coprime p ∧ 1 ≤ δ * p ∧
      ∃ U : Fin C → Finset (ZMod (p^2)), (∀ i, (U i).card ≤ p) ∧
        (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
        ∀ l r : Fin (q^2+1) → Fin C, (∀ i, l i ≠ r i) →
          ∃ Z : Finset (ZMod (p^2)), (1-δ)*(↑(p^2 : ℕ) : ℝ) ≤ (Z.card:ℝ) ∧
            ∀ z ∈ Z, ∀ i, z ∈ U (l i) + U (r i) := by
  let k := C + M + q
  let A := (q^2+1)*(4*(k.factorial+1))
  obtain ⟨n,hn⟩ := exists_nat_gt ((A:ℝ)/δ)
  let h := n+2
  have hh : 1 < h := by unfold h; omega
  have hlarge : n < p k h := by
    have := Nat.le_mul_of_pos_left h k.factorial_pos
    unfold p
    omega
  have budget : (A:ℝ) ≤ δ * p k h := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp (hn.trans (by exact_mod_cast hlarge : (n:ℝ) < p k h))).le
  have cop (t : ℕ) (ht : 0 < t) (htk : t ≤ k) : t.Coprime (p k h) := by
    obtain ⟨d,hd⟩ := Nat.dvd_factorial ht htk
    unfold p
    rw [hd,mul_assoc,Nat.coprime_add_mul_left_right]
    simp
  have hC : C ≤ k := by unfold k; omega
  refine ⟨p k h, by omega, cop M hM (by unfold k; omega), cop q hq (by unfold k; omega),
    le_trans (by exact_mod_cast (show 1 ≤ A from (show 0 < A by unfold A; positivity))) budget, ?_⟩
  rw [pow_two (p k h)]
  refine ⟨fun i => track k h i, fun i => track_card k h i, ?_,
    common_tracks (q := q) hh hC δ budget⟩
  intro i j ne
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with lt | gt
  · exact (track_ordered hh lt (j.isLt.le.trans hC)).symm
  · exact track_ordered hh gt (i.isLt.le.trans hC)

end E819
