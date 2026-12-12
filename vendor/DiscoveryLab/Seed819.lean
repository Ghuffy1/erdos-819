import Phase
import Tracks
import Combine819

/- A single address per block. Each physical vertex belongs to at most one
   main track, so injection of ordered copy pairs survives the choice of sums. -/
noncomputable section
namespace E819
open Finset
open scoped Pointwise

/-- Count distinct addresses by the two coordinates of the CRT isomorphism. -/
private theorem address_count {M P : ℕ} [NeZero M] (e : ZMod (M*P) ≃+* ZMod M × ZMod P)
    (Z : ZMod M → Finset (ZMod P)) {δ : ℝ}
    (price : ∀ t, (1-δ)*(P:ℝ) ≤ (Z t).card) :
    let D := univ.biUnion (fun t => (Z t).image (fun z => e.symm (t,z)))
    (1-δ)*↑(M*P : ℕ) ≤ (D.card:ℝ) := by
  classical
  let row := fun t => (Z t).image (fun z => e.symm (t,z))
  have sep : (↑(univ : Finset (ZMod M)) : Set (ZMod M)).PairwiseDisjoint row := by
    intro t _ s _ ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp hy
    exact ne (congrArg Prod.fst (e.symm.injective hv.symm))
  have size (t) : (row t).card = (Z t).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (e.symm.injective h))
  change _ ≤ ((univ.biUnion row).card:ℝ)
  rw [card_biUnion sep,Nat.cast_sum]
  calc
    _ = ∑ _t : ZMod M, (1-δ)*(P:ℝ) := by
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
      ring
    _ ≤ _ := sum_le_sum (fun t _ => by rw [size]; exact price t)

/-- Fix the entire seed before the final scale N. -/
theorem seed (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/2) : Seed δ := by
  classical
  obtain ⟨M,q,C,hM,hmq,hq,cost,ρ,I,l,r,inj,pair⟩ := split_phase hd hu
  obtain ⟨p,hp,hmp,hqp,large,U,small,disj,cover⟩ := main_tracks δ hd hu C M q hM hq.pos
  have ne (t i) : l t i ≠ r t i := by
    intro h
    have hsel := (pair t i).2.1
    exact (pair t i).2.2 t hsel (h ▸ hsel)
  choose Z mass full using fun t => cover (l t) (r t) (ne t)
  letI : NeZero M := ⟨hM.ne'⟩
  let H := M*p^2
  have hH : 0 < H := by unfold H; positivity
  have hc : q.Coprime H :=
    (hq.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hmq) (Nat.le_of_dvd hM h))).mul_right
      (hqp.pow_right 2)
  let e := ZMod.chineseRemainder (hmp.pow_right 2)
  let c : ZMod M ≃ Fin M := Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_fin])
  let V := univ.biUnion (fun j => (U j).image (fun z => e.symm (ρ j,z)))
  let D := univ.biUnion (fun t => (Z t).image (fun z => e.symm (t,z)))
  have hD : (1-δ)*H ≤ (D.card:ℝ) := address_count e Z mass
  have root : Real.sqrt (2*H) = Real.sqrt (2*M)*p := by
    rw [show 2*(H:ℝ) = (2*(M:ℝ))*(p:ℝ)^2 by unfold H; push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsz : 1 ≤ δ * Real.sqrt (2*H) := by
    rw [root]
    exact large.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr
        (by have : (1:ℝ) ≤ M := by exact_mod_cast hM
            linarith))) hd.le)
  have hV : (V.card:ℝ) ≤ (1+δ) * q * Real.sqrt (2*H) := by
    have size : V.card ≤ C*p := by
      have h := card_biUnion_le_card_mul (univ : Finset (Fin C))
        (fun j => (U j).image (fun z => e.symm (ρ j,z))) p
        (fun j _ => card_image_le.trans (small j))
      simpa only [V,card_univ,Fintype.card_fin] using h
    rw [root,← mul_assoc]
    apply (Nat.cast_le.mpr size).trans
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg p)
  let t := fun d : ↥D => (e d.val).1
  have good (d : ↥D) : (e d.val).2 ∈ Z (t d) := by
    obtain ⟨s,_,hx⟩ := mem_biUnion.mp d.property
    obtain ⟨z,hz,he⟩ := mem_image.mp hx
    simp only [t,← he,e.apply_symm_apply]
    exact hz
  have supply (d : ↥D) (i) :
      ∃ a ∈ U (l (t d) i), ∃ b ∈ U (r (t d) i), a+b = (e d.val).2 :=
    Finset.mem_add.mp (full _ _ (good d) i)
  choose a ha b hb eq using supply
  let vertex := fun j z (h : z ∈ U j) =>
    (⟨e.symm (ρ j,z),mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ h⟩⟩ : ↥V)
  have recover (j k x y) (hx : x ∈ U j) (hy : y ∈ U k)
      (h : vertex j x hx = vertex k y hy) : j = k := by
    have e' : x = y := congrArg Prod.snd (e.symm.injective (congrArg Subtype.val h))
    by_contra hne
    exact disjoint_left.mp (disj j k hne) hx (e'.symm ▸ hy)
  let L := fun d i => vertex _ _ (ha d i)
  let R := fun d i => vertex _ _ (hb d i)
  let χ := fun v => c (e v).1
  let S := fun d : ↥D => {u : Fin M | c.symm u ∈ I (t d)}
  have mem (d j x) (hx : x ∈ U j) : χ (vertex j x hx).val ∈ S d ↔ ρ j ∈ I (t d) := by
    simp only [χ,S,vertex,Set.mem_setOf_eq,e.apply_symm_apply,c.symm_apply_apply]
  refine combine_seed hd hu hH hM hq hc hsz V D hV hD χ S L R ?_ ?_ ?_ ?_
  · intro d i
    apply e.injective
    rw [map_add]
    simp only [L,R,vertex,e.apply_symm_apply]
    exact Prod.ext (pair (t d) i).1 (eq d i)
  · intro d i j h
    exact inj (t d) (Prod.ext (recover _ _ _ _ (ha d i) (ha d j) (congrArg Prod.fst h))
      (recover _ _ _ _ (hb d i) (hb d j) (congrArg Prod.snd h)))
  · intro d i u h h'
    exact (pair (t d) i).2.2 (t u) ((mem u _ _ (ha d i)).mp h) ((mem u _ _ (hb d i)).mp h')
  · intro d i
    exact (mem d _ _ (ha d i)).mpr (pair (t d) i).2.1

end E819
