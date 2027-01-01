import PrincipalUnits
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
Use the topology given by a finite list of coordinates. In the application
these are the values on a basis of the character lattice over a local field.
No assumption of separability or connectedness is made on the local points.
-/
open Filter Topology
namespace TorusReuse
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
variable {K k : Type*} [NormedField K] [NormedField k]

theorem tendsto_frobenius [CharP K p] {x : K} (hx : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
  refine h.congr ?_
  intro n
  simp only [Function.comp_apply, ← norm_pow, sub_pow_char_pow, one_pow]

theorem local_kernel_box [NormedAlgebra ℚ_[l] k] [CharP K p] (hne : p ≠ l)
    {X I : Type*} [Monoid X] [TopologicalSpace X] [Fintype I]
    (a : I → X →* K) (ha : IsInducing (fun x i => a i x))
    (f : X →* k) (hf : Continuous f) :
    ∃ N : Set K, IsOpen N ∧ (1 : K) ∈ N ∧
      ∀ x : X, (∀ i, a i x ∈ N) → f x = 1 := by
  let emb : X → (I → K) := fun x i => a i x
  have he : {x | ‖f x - 1‖ < 1} ∈ 𝓝 (1 : X) := by
    exact (isOpen_lt (hf.sub continuous_const |>.norm) continuous_const).mem_nhds
      (by simp)
  rw [ha.nhds_eq_comap] at he
  obtain ⟨S,hS,hsub⟩ := mem_comap.mp he
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨Metric.ball 1 (min r 1), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hr zero_lt_one), ?_⟩
  intro x hx
  have hi (i : I) : dist (a i x) 1 < min r 1 := hx i
  have hemb : emb x ∈ Metric.ball (emb 1) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    simpa only [emb, map_one] using (lt_min_iff.mp (hi i)).1
  have hfx : ‖f x - 1‖ < 1 := hsub (hrS hemb)
  apply elladic_unit_eq_one hne hfx
  have ht : Tendsto (fun n : ℕ => x^(p^n)) atTop (𝓝 1) := by
    apply ha.tendsto_nhds_iff.mpr
    refine tendsto_pi_nhds.mpr ?_
    intro i
    have hni : ‖a i x - 1‖ < 1 := by
      rw [← dist_eq_norm]
      exact (lt_min_iff.mp (hi i)).2
    simpa only [Function.comp_apply, map_pow, map_one] using
      (tendsto_frobenius (p := p) hni)
  simpa only [Function.comp_def, map_one, map_pow] using (hf.tendsto 1).comp ht
end TorusReuse
#print axioms TorusReuse.tendsto_frobenius
#print axioms TorusReuse.local_kernel_box
