import Base

/- From actual sums to eligible private slots. The private coordinates themselves
   are supplied by GPT Astra / Discovery Lab, A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0. -/
noncomputable section
namespace E819
open Finset RO0001.Matching
open scoped Pointwise

/-- In a matching, look up either endpoint of a used slot. Unused vertices
    get individual groups. Equality of positions is not used to choose a slot. -/
theorem slot_table {D V K G : Type} [AddCommMonoid G] (z : V → G) (a : D → G)
    (ha : Function.Injective a) (l r : D → Option K → V)
    (hs : ∀ d i, z (l d i) + z (r d i) = a d)
    (hl : ∀ d, Function.Injective (l d)) (hr : ∀ d, Function.Injective (r d))
    (sep : ∀ d i j, l d i ≠ r d j) :
    ∃ S : Slots K D V, ∀ d i, Eligible S d i (l d i) (r d i) := by
  classical
  let used := fun d v i => l d i = v ∨ r d i = v
  let g := fun d v => if h : ∃ i, used d v i then
      (Sum.inl h.choose : Option K ⊕ V) else Sum.inr v
  have unique (d v i j) (hi : used d v i) (hj : used d v j) : i = j := by
    rcases hi with h | h <;> rcases hj with e | e
    · exact hl d (h.trans e.symm)
    · exact (sep d i j (h.trans e.symm)).elim
    · exact (sep d j i (e.trans h.symm)).elim
    · exact hr d (h.trans e.symm)
  have lookup (d v i) (h : used d v i) : g d v = .inl i := by
    have hp : ∃ j, used d v j := ⟨i,h⟩
    exact (dif_pos hp).trans (congrArg Sum.inl (unique d v _ _ hp.choose_spec h))
  let high := fun d v => decide (∃ i, r d i = v)
  refine ⟨⟨g,high⟩, fun d i => ⟨lookup d _ i (.inl rfl),lookup d _ i (.inr rfl),?_,?_,?_⟩⟩
  · have no : ¬ ∃ j, r d j = l d i := fun ⟨j,h⟩ => sep d i j h.symm
    exact decide_eq_false no
  · exact decide_eq_true (show ∃ j, r d j = r d i from ⟨i,rfl⟩)
  · intro e he eq
    change g e (l d i) = g e (r d i) at eq
    have ne := sep d i i
    unfold g at eq
    split at eq <;> split at eq
    · rename_i hu hv
      have x := hu.choose_spec
      have y : used e (r d i) hu.choose := (Sum.inl.inj eq).symm ▸ hv.choose_spec
      apply he
      apply ha
      rw [← hs e hu.choose,← hs d i]
      rcases x with hx|hx <;> rcases y with hy|hy
      · exact (ne (hx.symm.trans hy)).elim
      · rw [hx,hy]
      · rw [hx,hy,add_comm]
      · exact (ne (hx.symm.trans hy)).elim
    · contradiction
    · contradiction
    · exact ne (Sum.inr.inj eq)

/-- The same finite field and the same fiber for a vertex serve all addresses.
    The two injectivity requirements are derived by cancellation of sums. -/
theorem matched_fibers {H q : ℕ} (hH : 0 < H) (hq : q.Prime) (hc : q.Coprime H)
    {δ : ℝ} (hd : 0 < δ) (V D : Finset (ZMod H))
    (l r : ↥D → Fin (q^2+1) → ↥V) (short : ↥D → Set ↥V)
    (hs : ∀ d i, (l d i).val + (r d i).val = d.val)
    (hinj : ∀ d, Function.Injective (fun i => (l d i, r d i)))
    (safe : ∀ d i b, l d i ∈ short b → r d i ∉ short b)
    (touch : ∀ d i, l d i ∈ short d) :
    ∃ T : ℕ, 0 < T ∧ T.Coprime H ∧
      ∃ (F : ↥V → Finset (ZMod T)) (R : Finset (ZMod T)),
        (∀ v, (q:ℝ) * (F v).card ≤ (1+δ) * Real.sqrt T) ∧
        (1-δ) * T ≤ (R.card:ℝ) ∧
        ∀ d, ∀ u ∈ R, ∃ i, ∃ a ∈ F (l d i), ∃ b ∈ F (r d i), a + b = u := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  let K := GaloisField q 2
  have hK : Nat.card K = q^2 := GaloisField.card q 2 (by decide)
  letI : Finite K := (Nat.card_pos_iff.mp (by rw [hK]; exact pow_pos hq.pos _)).2
  letI := Fintype.ofFinite K
  let σ : Option K ≃ Fin (q^2+1) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_option,← Nat.card_eq_fintype_card,hK])
  have hl (d) : Function.Injective (l d) := by
    intro i j h
    have e := (hs d i).trans (hs d j).symm
    rw [h] at e
    exact hinj d (Prod.ext h (Subtype.ext (add_left_cancel e)))
  have hr (d) : Function.Injective (r d) := by
    intro i j h
    have e := (hs d i).trans (hs d j).symm
    rw [h] at e
    exact hinj d (Prod.ext (Subtype.ext (add_right_cancel e)) h)
  have sep (d i j) : l d i ≠ r d j := by
    intro h
    exact safe d j d (touch d j) (h ▸ touch d i)
  obtain ⟨S,he⟩ := slot_table (fun v : ↥V => v.val) (fun d : ↥D => d.val)
    Subtype.val_injective (fun d i => l d (σ i)) (fun d i => r d (σ i))
    (fun d i => hs d (σ i)) (fun d => (hl d).comp σ.injective)
    (fun d => (hr d).comp σ.injective) (fun d i j => sep d (σ i) (σ j))
  let long := (Fintype.equivFin ↥V).toEmbedding.trans Fin.castSuccEmb
  obtain ⟨T,hT,hcT,F,R,hF,hR,hit⟩ := cyclic_family q hK hH hc (Nat.succ_pos _) long S short
    (fun d i => l d (σ i)) (fun d i => r d (σ i)) he
    (fun d i => safe d (σ i)) (fun d i => touch d (σ i)) hd
  refine ⟨T,hT,hcT,F,R,hF,hR,fun d u hu => ?_⟩
  obtain ⟨i,hi⟩ := hit d u hu
  exact ⟨σ i,hi⟩

end E819
