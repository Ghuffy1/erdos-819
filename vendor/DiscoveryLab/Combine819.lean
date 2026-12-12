import Slots819

/-! Combine the matched coarse set with one common family of fibers. -/
noncomputable section
namespace E819
open Finset
open scoped Pointwise

/-- Each selected pair of coarse and fine requests has a witness in the
same cyclic set. Its color is read from the coarse coordinate alone. -/
theorem combine_seed {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2)
    {H M q : ℕ} (hH : 0 < H) (hM : 0 < M) (hq : q.Prime) (hc : q.Coprime H)
    (hsz : 1 ≤ δ * Real.sqrt (2*H)) (V D : Finset (ZMod H))
    (cost : (V.card : ℝ) ≤ (1+δ) * q * Real.sqrt (2*H))
    (mass : (1-δ) * H ≤ (D.card:ℝ)) (χ : ZMod H → Fin M) (I : ↥D → Set (Fin M))
    (l r : ↥D → Fin (q^2+1) → ↥V)
    (hs : ∀ d i, (l d i).val + (r d i).val = d.val)
    (hinj : ∀ d, Function.Injective (fun i => (l d i, r d i)))
    (safe : ∀ d i b, χ (l d i).val ∈ I b → χ (r d i).val ∉ I b)
    (touch : ∀ d i, χ (l d i).val ∈ I d) : Seed δ := by
  classical
  let short := fun d => {v : ↥V | χ v.val ∈ I d}
  obtain ⟨T,hT,ht,F,R,hF,hR,hit⟩ :=
    matched_fibers hH hq hc hd V D l r short hs hinj safe touch
  let e := ZMod.chineseRemainder ht.symm
  let W := fun v : ↥V => (F v).image (fun a => e.symm (v.val,a))
  let X := univ.biUnion W
  let Y := (D ×ˢ R).image e.symm
  let color := fun x => χ (e x).1
  refine ⟨H*T,M,Nat.mul_pos hH hT,hM,?_,X,Y,color,?_,?_,?_⟩
  · have le : (H:ℝ) ≤ ↑(H*T) := by exact_mod_cast Nat.le_mul_of_pos_right H hT
    exact hsz.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left le (by norm_num))) hd.le)
  · have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have sum : (X.card:ℝ) ≤ ∑ v : ↥V, ((F v).card:ℝ) := by
      have s : X.card ≤ ∑ v : ↥V, (F v).card :=
        card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le)
      exact_mod_cast s
    apply le_of_mul_le_mul_left _ hq'
    calc
      _ ≤ q * (∑ v : ↥V, ((F v).card:ℝ)) := mul_le_mul_of_nonneg_left sum hq'.le
      _ = ∑ v : ↥V, (q:ℝ) * (F v).card := mul_sum ..
      _ ≤ ∑ _v : ↥V, (1+δ) * Real.sqrt T := sum_le_sum (fun v _ => hF v)
      _ = (V.card:ℝ) * ((1+δ) * Real.sqrt T) := by simp
      _ ≤ ((1+δ) * q * Real.sqrt (2*H)) * ((1+δ) * Real.sqrt T) :=
        mul_le_mul_of_nonneg_right cost (by positivity)
      _ = q * ((1+δ)^2 * Real.sqrt (2*↑(H*T))) := by
        rw [Nat.cast_mul,← mul_assoc (2:ℝ),Real.sqrt_mul (by positivity : 0 ≤ 2*(H:ℝ))]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+δ) (by decide : 2 ≤ 3)) (by positivity)) hq'.le
  · have hY : Y.card = D.card * R.card := by
      unfold Y
      rw [card_image_of_injective _ e.symm.injective,card_product]
    have hδ : 0 ≤ 1-δ := by linarith
    rw [hY,Nat.cast_mul,Nat.cast_mul]
    calc
      _ = ((1-δ) * (H:ℝ)) * ((1-δ) * T) := by ring
      _ ≤ _ := mul_le_mul mass hR (by positivity) (by positivity)
  · intro y hy
    obtain ⟨⟨d,u⟩,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hd',hu'⟩ := mem_product.mp hx
    let t : ↥D := ⟨d,hd'⟩
    obtain ⟨i,a,ha,b,hb,hab⟩ := hit t u hu'
    have mem (v : ↥V) (z) (hz : z ∈ F v) : e.symm (v.val,z) ∈ X :=
      mem_biUnion.mpr ⟨v,mem_univ _,mem_image_of_mem _ hz⟩
    refine ⟨_,mem (l t i) a ha,_,mem (r t i) b hb,?_,?_⟩
    · rw [← map_add]
      exact congrArg e.symm (Prod.ext (hs t i) hab)
    · change χ (e (e.symm ((l t i).val,a))).1 ≠ χ (e (e.symm ((r t i).val,b))).1
      rw [e.apply_symm_apply,e.apply_symm_apply]
      intro eq
      exact safe t i t (touch t i) (eq ▸ touch t i)

end E819

