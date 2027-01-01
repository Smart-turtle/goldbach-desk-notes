import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
A principal-unit criterion for the open-kernel argument. No continuity
of the eventual abstract embedding of the target into the complex field
is needed. The underlying valuation on the target is nonarchimedean.
-/
open Filter Topology
namespace TorusReuse
variable {k : Type*} [NormedField k]

private lemma close_norm [IsUltrametricDist k] {x y : k}
    (h : ‖x-y‖ < 1) (hy : ‖y‖ = 1) : ‖x‖ = 1 := by
  have hl : ‖x-y‖ < ‖y‖ := by rwa [hy]
  calc
    ‖x‖ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
    _ = max ‖x-y‖ ‖y‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hl.ne
    _ = 1 := (max_eq_right hl.le).trans hy

theorem unit_pow_distance [IsUltrametricDist k] {p : ℕ}
    (hp : ‖(p:k)‖ = 1) {x : k} (hx : ‖x-1‖ < 1) : ‖x^p-1‖ = ‖x-1‖ := by
  have hn : ‖x‖ = 1 := close_norm hx norm_one
  have hg (m : ℕ) : ‖x^m-1‖ < 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show x^(m+1)-1 = x*(x^m-1)+(x-1) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hx)
      rwa [norm_mul, hn, one_mul]
  have hs (m : ℕ) : ‖(∑ i ∈ Finset.range m, x^i) - (m:k)‖ < 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih (hg m))
  rw [← geom_sum_mul x p, norm_mul, close_norm (hs p) hp, one_mul]

theorem unit_eq_one_of_tendsto [IsUltrametricDist k] {p : ℕ}
    (hp : ‖(p:k)‖ = 1) {x : k} (hx : ‖x-1‖ < 1)
    (ht : Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1)) : x = 1 := by
  have he (n : ℕ) : ‖x^(p^n) - 1‖ = ‖x-1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, unit_pow_distance hp (ih.trans_lt hx), ih]
  have hl := (ht.sub_const 1).norm
  have hc : Tendsto (fun _ : ℕ => ‖x-1‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, he] using hl
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc))

theorem elladic_unit_eq_one {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    [NormedAlgebra ℚ_[l] k] (hne : p ≠ l) {x : k} (hx : ‖x-1‖ < 1)
    (ht : Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1)) : x = 1 := by
  let _ : IsUltrametricDist k := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  have hp : ‖(p:k)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] k) p, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr
      (Nat.coprime_primes (Fact.out : l.Prime) (Fact.out : p.Prime) |>.mpr hne.symm)
  exact unit_eq_one_of_tendsto hp hx ht

end TorusReuse
#print axioms TorusReuse.unit_pow_distance
#print axioms TorusReuse.unit_eq_one_of_tendsto
#print axioms TorusReuse.elladic_unit_eq_one
