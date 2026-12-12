import TruncatedSums

/- Harness only. Counts eligible integers by an existential predicate. -/
namespace Review819
open Filter Finset Asymptotics
open scoped Pointwise Topology
def count (N : ℕ) (A : Finset ℕ) : ℕ :=
  ((Icc 1 N).filter (fun s => ∃ a ∈ A, ∃ b ∈ A, a + b = s)).card
def maximum (N : ℕ) : ℕ :=
  (powersetCard (Nat.sqrt N) (Icc 1 N)).sup (count N)

theorem scores (N : ℕ) (A : Finset ℕ) :
    count N A = ((A + A) ∩ Icc 1 N).card := by
  unfold count
  congr 1
  ext s
  rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_add, and_comm]

theorem agrees (N : ℕ) : maximum N = Truncated.best N := by
  have same : count N = Truncated.score N := funext (scores N)
  unfold maximum Truncated.best
  rw [same]

theorem intended : (fun N : ℕ => (maximum N : ℝ)) ~[atTop] (fun N => (N:ℝ)/2) := by
  have e : maximum = Truncated.best := funext agrees
  rw [e]
  exact Truncated.erdos_819

example : (fun N : ℕ => (maximum N : ℝ)) ~[atTop] (fun N => (N:ℝ)/2) := intended
end Review819
