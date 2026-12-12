import ROCore.UniversalLaw
import ROCore.Deployment
import ROCore.EconomicalBuffers
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Powerset

/- Integer scores, cyclic sums and common fibres.
   Uses GPT Astra / Discovery Lab, A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0. -/
noncomputable section
namespace E819
open Filter Finset
open scoped Pointwise Topology

def score (N : ℕ) (A : Finset ℕ) : ℕ := ((A + A) ∩ Icc 1 N).card
def f (N : ℕ) : ℕ := (powersetCard (Nat.sqrt N) (Icc 1 N)).sup (score N)
def Goal819 : Prop := Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (𝓝 (1/2 : ℝ))

/-- Adding a point creates at most one sum per new partner, including itself. -/
theorem unordered (A : Finset ℕ) : 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have incl : insert a A + insert a A ⊆
        (A+A) ∪ ((insert a A).image (fun x => a+x)) := by
      intro s hs
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hs
      rcases mem_insert.mp hx with rfl | h
      · exact mem_union_right _ (mem_image_of_mem _ hy)
      rcases mem_insert.mp hy with hy' | h'
      · exact mem_union_right _ (mem_image.mpr ⟨x,hx,by rw [hy',add_comm]⟩)
      exact mem_union_left _ (Finset.mem_add.mpr ⟨x,h,y,h',rfl⟩)
    have lim := (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_image_le _))
    rw [card_insert_of_not_mem ha] at lim ⊢
    nlinarith

theorem upper (N : ℕ) : 2 * f N ≤ N + Nat.sqrt N := by
  have h : f N ≤ (N + Nat.sqrt N)/2 := by
    apply Finset.sup_le
    intro A hA
    have hcard := (mem_powersetCard.mp hA).2
    have h' := (Nat.mul_le_mul_left 2
      (show score N A ≤ (A+A).card from card_le_card inter_subset_left)).trans (unordered A)
    rw [hcard] at h'
    have hs := Nat.sqrt_le N
    nlinarith [Nat.div_add_mod (N + Nat.sqrt N) 2, Nat.mod_lt (N + Nat.sqrt N) (by decide : 0 < 2)]
  omega

theorem pad (N : ℕ) (B : Finset ℕ) (hw : B ⊆ Icc 1 N)
    (hb : B.card ≤ Nat.sqrt N) (hs : B+B ⊆ Icc 1 N) : (B+B).card ≤ f N := by
  have ht : Nat.sqrt N ≤ (Icc 1 N).card := by
    simpa using Nat.sqrt_le_self N
  obtain ⟨A,hBA,hA,hk⟩ := Finset.exists_subsuperset_card_eq hw hb ht
  have ha : A ∈ powersetCard (Nat.sqrt N) (Icc 1 N) := mem_powersetCard.mpr ⟨hA,hk⟩
  refine le_trans ?_ (Finset.le_sup (f := score N) ha)
  apply Finset.card_le_card
  intro s h
  obtain ⟨a,xa,b,xb,e⟩ := Finset.mem_add.mp h
  exact mem_inter.mpr ⟨Finset.mem_add.mpr ⟨a,hBA xa,b,hBA xb,e⟩,hs h⟩

open ROCore.Cyclic

/-- Two main tracks of distinct slopes can meet only at low digit zero.
    This works over a composite modulus. -/
theorem main_ne {p a b d x y : ℤ} (hx : 0 < x ∧ x < p) (hy : 0 < y ∧ y < p)
    (inv : (a-b)*d ≡ 1 [ZMOD p]) : point p a x 0 ≠ point p b y 0 := by
  intro he
  simp only [point,add_zero] at he
  have low := congrArg (fun z : ℤ => z % p) he
  simp [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hx.1.le hx.2,
    Int.emod_eq_of_lt hy.1.le hy.2] at low
  subst y
  have hp : p ≠ 0 := by omega
  have eq : a*x ≡ b*x [ZMOD p] := mul_left_cancel₀ hp (add_left_cancel he)
  have z : (a-b)*x ≡ 0 [ZMOD p] := by
    simpa [sub_mul] using eq.sub (Int.ModEq.refl (b*x))
  have z' : x ≡ 0 [ZMOD p] := calc
    x = 1*x := by ring
    _ ≡ (a-b)*d*x [ZMOD p] := (inv.mul_right x).symm
    _ = (a-b)*x*d := by ring
    _ ≡ 0 [ZMOD p] := by simpa using z.mul_right d
  have h := z'.eq
  rw [Int.emod_eq_of_lt hx.1.le hx.2,Int.zero_emod] at h
  omega

open ROCore ROCore.TagFibers ROCore.TagWords ROCore.BufferResponse ROCore.Buffers
open ROCore.PrivateCoordinates RO0001.Matching ROCore.Deployment

/-- The macro address is a separate coordinate. The zero integer stride
    is used only inside realize_block, never in economical_buffers. -/
theorem cyclic_block {D K V : Type} {p k n f P : ℕ} [NeZero p]
    (S : Slots K D V) (d : D) (loc : D ⊕ D ↪ Fin n)
    (H : V → AddSubgroup (Labels p n f))
    (sel : ∀ a b : Fin f → ZMod p, ∃ i : Option K, ∀ l r, Eligible S d i l r →
      ∀ ψ : Labels p n f, ψ (loc (.inl d)) = a → ψ (loc (.inr d)) = b →
      ∃ x∈H l, ∃ y∈H r, x+y=ψ)
    (W : System k P) (hP : 0<P) (short : D → Set V) (long : V ↪ Fin k)
    (l r : Option K → V) (he : ∀ i, Eligible S d i (l i) (r i))
    (safe : ∀ i b, l i ∈ short b → r i ∉ short b)
    (touch : ∀ i, l i ∈ short d)
    (u : Fin (period p P (n*f))) (good : (u.val:ℤ) ∉
      MicroAddresses.excluded (n*f) p P (bad W)) :
    let U := fun v j => row W (digitType (f := f) loc short long (fun x => some (long x)) v j)
    ∃ i, ∃ a ∈ fiber P (H (l i)) (U (l i)), ∃ b ∈ fiber P (H (r i)) (U (r i)),
      (a : ZMod (period p P (n*f))) + (b : ZMod (period p P (n*f))) = u.val := by
  let top := fun x => some (long x)
  have diff (i) : top (l i) ≠ top (r i) := by
    intro h
    have eq := long.injective (Option.some.inj h)
    have hlo := (he i).2.2.1
    rw [eq,(he i).2.2.2.1] at hlo
    contradiction
  have ans := realize_block S d loc H sel W hP short long top (fun _ => 0) 0 0
    (fun i => top (l i)) (fun i => top (r i)) diff
    (fun i x y => x = l i ∧ y = r i)
    (fun i _ _ => ⟨l i,r i,he i,⟨rfl,rfl⟩,by simp,Or.inl ⟨rfl,rfl⟩,safe i,Or.inl (touch i)⟩)
    u good
  obtain ⟨i,x,y,⟨hx,hy⟩,c,_,h⟩ := ans
  subst x
  subst y
  obtain ⟨a,ha,b,hb,eq⟩ := h false
  refine ⟨i,a,ha,b,hb,?_⟩
  have hc := congrArg (fun z : ℤ => (z : ZMod (period p P (n*f)))) eq
  simpa [RO0001.Recovery.bit] using hc

/-- The same budget, subgroup assignment and common good set work for all
    blocks. Only eligibility and the short-side predicates are inputs. -/
theorem cyclic_family {D K V : Type} [Field K] [Finite K] [Finite D] [Finite V]
    (q : ℕ) [Fact q.Prime] [Algebra (ZMod q) K] (hq : Nat.card K = q^2)
    {m k : ℕ} (hm : 0 < m) (hc : q.Coprime m) (hk : 0 < k)
    (long : V ↪ Fin k) (S : Slots K D V) (short : D → Set V)
    (l r : D → Option K → V)
    (he : ∀ d i, Eligible S d i (l d i) (r d i))
    (safe : ∀ d i b, l d i ∈ short b → r d i ∉ short b)
    (touch : ∀ d i, l d i ∈ short d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧ T.Coprime m ∧
      ∃ (F : V → Finset (ZMod T)) (R : Finset (ZMod T)),
        (∀ v, (q:ℝ) * (F v).card ≤ (1+δ) * Real.sqrt T) ∧
        (1-δ) * T ≤ (R.card:ℝ) ∧
        ∀ d, ∀ u ∈ R, ∃ i, ∃ a ∈ F (l d i), ∃ b ∈ F (r d i), a + b = u := by
  classical
  obtain ⟨n,f,loc,H,price,sel⟩ := coordinate_slots q q hq S
  obtain ⟨P,hP,copr,W,budget,bound⟩ := economical_buffers n f k m 0 hk hm hc hδ hδ
  let T := period q P (n*f)
  have hT : 0 < T := by
    have hq0 := (Fact.out : q.Prime).pos
    unfold T period
    positivity
  letI : NeZero T := ⟨hT.ne'⟩
  let types := digitType (f := f) loc short long (fun v => some (long v))
  let U := fun v j => row W (types v j)
  let F := fun v => (fiber P (H v) (U v)).image (fun z : ℤ => (z : ZMod T))
  let bads := MicroAddresses.excluded (n*f) q P (bad W)
  let B := bads.image (fun z : ℤ => (z : ZMod T))
  refine ⟨T,hT,copr,F,Bᶜ,?_,?_,?_⟩
  · intro v
    apply le_trans _ (bound q (H v) (price v) (types v))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (by positivity)
  · have cc : Bᶜ.card + B.card = T := by
      rw [card_compl_add_card,ZMod.card]
    have cb : (B.card:ℝ) ≤ δ*T := le_trans (Nat.cast_le.mpr card_image_le) budget
    have cc' : (Bᶜ.card:ℝ) + B.card = T := by exact_mod_cast cc
    linarith
  · intro d u hu
    have ok : (u.val:ℤ) ∉ bads := by
      intro badu
      exact (mem_compl.mp hu) (mem_image.mpr ⟨_,badu,by simp⟩)
    obtain ⟨i,a,ha,b,hb,eq⟩ := cyclic_block S d loc H (sel d) W hP short long
      (l d) (r d) (he d) (safe d) (touch d) ⟨u.val,u.val_lt⟩ ok
    refine ⟨i,_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,?_⟩
    exact eq.trans (ZMod.natCast_zmod_val u)

/-- Positive representatives of a cyclic set. The affine projection
    recovers its modular sumset from sums in the physical window. -/
theorem readout {N L : ℕ} [NeZero L] (h : 2 * L ≤ N)
    (A : Finset (ZMod L)) (cost : A.card ≤ Nat.sqrt N) : (A+A).card ≤ f N := by
  let B := A.image (fun x => x.val + 1)
  have bound (z) (hz : z ∈ B) : 1 ≤ z ∧ z ≤ L := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have := x.val_lt
    omega
  have hw : B ⊆ Icc 1 N := fun z hz => mem_Icc.mpr (by have := bound z hz; omega)
  have hs : B+B ⊆ Icc 1 N := by
    intro s h'
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp h'
    have := bound x hx
    have := bound y hy
    exact mem_Icc.mpr (by omega)
  have inc : A+A ⊆ (B+B).image (fun s : ℕ => (s : ZMod L) - 2) := by
    intro s hs'
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hs'
    refine mem_image.mpr ⟨_,Finset.mem_add.mpr ⟨_,mem_image_of_mem _ hx,
      _,mem_image_of_mem _ hy,rfl⟩,?_⟩
    simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    ring
  exact (card_le_card inc).trans (card_image_le.trans (pad N B hw (card_image_le.trans cost) hs))


def Seed (δ : ℝ) : Prop :=
  ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ 1 ≤ δ * Real.sqrt (2*L) ∧
    ∃ (X Y : Finset (ZMod L)) (χ : ZMod L → Fin M),
      (X.card:ℝ) ≤ (1+δ)^3 * Real.sqrt (2*L) ∧ (1-δ)^2 * L ≤ (Y.card:ℝ) ∧
      ∀ y ∈ Y, ∃ x ∈ X, ∃ x' ∈ X, x + x' = y ∧ χ x ≠ χ x'

def FullTracks : Prop := ∀ (M h : ℕ), 1 < h →
  let p := 1+M.factorial*h
  ∃ U : Fin M → Finset (ZMod (p^2)), (∀ i, (U i).card ≤ p+M.factorial) ∧
    (∀ i j, i ≠ j → ∀ z, z ∈ U i + U j)

end E819
