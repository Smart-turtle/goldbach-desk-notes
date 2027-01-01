import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-!
Apply the explicit transfer of Birkbeck, arXiv:1811.04819v2, Proposition 2.1.1.
Here h is the order of geometric Frobenius in the decomposition group.
orb y i is the i-th Frobenius translate of y on the cocharacter lattice.
For a chain [y|g] let n be the geometric degree of g.
The i-th carry in the transfer has valuation floor((i+n)/h).
The following argument handles all integers n, including negative degrees.
-/
namespace TorusReuse

private lemma carry_change {h : ℕ} (hh : 0 < h) (n : ℤ) (i : ℕ) (hi : i < h) :
    ((i : ℤ) + (n + 1)) / (h : ℤ) - ((i : ℤ) + n) / (h : ℤ) =
      if (i : ℤ) = (-(n+1)) % (h : ℤ) then 1 else 0 := by
  have hp : (0 : ℤ) < h := by omega
  let r := (-(n+1)) % (h : ℤ)
  let q := (-(n+1)) / (h : ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hr' : r < h := Int.emod_lt_of_pos _ hp
  have hqr : r + q * (h : ℤ) = -(n+1) := Int.emod_add_ediv_mul _ _
  rw [show (i : ℤ)+(n+1) = ((i : ℤ)-r) - q*(h : ℤ) by omega,
      show (i : ℤ)+n = ((i : ℤ)-r-1) - q*(h : ℤ) by omega,
      Int.sub_mul_ediv_right _ _ hp.ne', Int.sub_mul_ediv_right _ _ hp.ne']
  change _ = if (i : ℤ) = r then 1 else 0
  by_cases hl : (i : ℤ) < r
  · rw [Int.ediv_eq_neg_one_of_neg_of_le (by omega : (i : ℤ)-r < 0) (by omega),
        Int.ediv_eq_neg_one_of_neg_of_le (by omega : (i : ℤ)-r-1 < 0) (by omega),
        ite_eq_right (by omega)]
    omega
  rw [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (i : ℤ)-r) (by omega)]
  by_cases he : (i : ℤ) = r
  · rw [Int.ediv_eq_neg_one_of_neg_of_le (by omega : (i : ℤ)-r-1 < 0) (by omega),
        ite_eq_left he]
    omega
  rw [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (i : ℤ)-r-1) (by omega), ite_eq_right he]
  omega

variable {Y D : Type*} [AddCommGroup Y] [AddCommGroup D]

/-- Valuation of the explicit transfer on one bar symbol. -/
def weightedCarry (h : ℕ) (u : ℤ → Y) (n : ℤ) : Y :=
  ∑ i ∈ Finset.range h, (((i : ℤ) + n) / (h : ℤ)) • u i

theorem weightedCarry_succ {h : ℕ} (hh : 0 < h)
    {u : ℤ → Y} (period : Function.Periodic u (h : ℤ)) (n : ℤ) :
    weightedCarry h u (n + 1) = weightedCarry h u n + u (-(n + 1)) := by
  have hp : (0 : ℤ) < h := by omega
  let r := (-(n+1)) % (h : ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hr' : r < h := Int.emod_lt_of_pos _ hp
  have hmod : u r = u (-(n+1)) := by
    have hi := period.int_mul ((-(n+1))/(h : ℤ)) r
    rw [Int.cast_id] at hi
    rw [show r + ((-(n+1)) / (h : ℤ)) * (h : ℤ) = -(n+1) from
      Int.emod_add_ediv_mul _ _] at hi
    exact hi.symm
  apply sub_eq_iff_eq_add'.mp
  unfold weightedCarry
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range h, if (i : ℤ) = r then u i else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [sub_eq_add_neg, ← sub_zsmul, carry_change hh n i (Finset.mem_range.mp hi)]
      by_cases e : (i : ℤ) = r
      · rw [ite_eq_left e, ite_eq_left e, one_zsmul]
      · rw [ite_eq_right e, ite_eq_right e, zero_zsmul]
    _ = u (-(n+1)) := by
      rw [Finset.sum_eq_single_of_mem r.toNat (Finset.mem_range.mpr (by omega))]
      · rw [Int.toNat_of_nonneg hr, ite_eq_left rfl, hmod]
      · intro b _ hb
        exact ite_eq_right (by omega)

theorem weightedCarry_zero {h : ℕ} (u : ℤ → Y) : weightedCarry h u 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have ht := Finset.mem_range.mp hi
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_zsmul]

/-- A cocycle with no inertia contribution is determined by its generator.
The boundary correction is retained: this is a statement even for a non-cycle. -/
theorem symbol_evaluation {h : ℕ} (hh : 0 < h) (y : Y)
    {u : ℤ → Y} (period : Function.Periodic u (h : ℤ)) (hu : u 0 = y)
    (F : Y →+ D) (z : ℤ → D) (hz : z 0 = 0)
    (hs : ∀ n : ℤ, z (n + 1) = z n + F (u (-n))) (n : ℤ) :
    z n = F (weightedCarry h u n + y - u (-n)) := by
  have step (i : ℤ) :
      z (i + 1) = F (weightedCarry h u (i + 1) + y - u (-(i+1))) ↔
      z i = F (weightedCarry h u i + y - u (-i)) := by
    rw [hs, weightedCarry_succ hh period,
      show weightedCarry h u i + u (-(i + 1)) + y - u (-(i + 1)) =
        weightedCarry h u i + y by abel,
      map_sub]
    exact eq_sub_iff_add_eq.symm
  induction n using Int.induction_on with
  | zero => simp [hz, weightedCarry_zero, hu]
  | succ n ih => exact (step n).mpr ih
  | pred n ih =>
    apply (step _).mp
    simpa using ih

/-- The boundary correction cancels for every finite bar cycle. -/
theorem cycle_evaluation {I : Type*} (s : Finset I) (h : ℕ) (hh : 0 < h)
    (y : I → Y) (u : I → ℤ → Y) (n : I → ℤ)
    (period : ∀ i, Function.Periodic (u i) (h : ℤ)) (hu : ∀ i, u i 0 = y i)
    (F : Y →+ D) (z : I → ℤ → D) (hz : ∀ i, z i 0 = 0)
    (hs : ∀ i (m : ℤ), z i (m + 1) = z i m + F (u i (-m)))
    (cycle : ∑ i ∈ s, (u i (-(n i)) - y i) = 0) :
    ∑ i ∈ s, z i (n i) = F (∑ i ∈ s, weightedCarry h (u i) (n i)) := by
  simp_rw [fun i => symbol_evaluation hh (y i) (period i) (hu i) F (z i) (hz i) (hs i) (n i)]
  rw [← map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at cycle
  rw [cycle, add_sub_cancel_right]

end TorusReuse
#print axioms TorusReuse.weightedCarry_succ
#print axioms TorusReuse.symbol_evaluation
#print axioms TorusReuse.cycle_evaluation
