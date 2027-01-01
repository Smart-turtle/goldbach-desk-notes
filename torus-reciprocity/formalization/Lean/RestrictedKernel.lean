import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Data.Finset.Insert
import Mathlib.Topology.Order.Basic

/-!
Finite truncations in the actual restricted-product topology. No countability,
local compactness, or openness assumption on the specified subgroups is needed.
-/

open Filter Topology RestrictedProduct

namespace TorusReuse
variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
    {U : (i : ι) → Subgroup (G i)}

def cut (x : Πʳ i, [G i, U i]) (s : Finset ι) : Πʳ i, [G i, U i] :=
  RestrictedProduct.mk (fun i => if i ∈ s then x i else 1) (by
    filter_upwards [x.2] with i hi
    change x i ∈ U i at hi
    by_cases h : i ∈ s
    · rw [ite_eq_left h]; exact hi
    · rw [ite_eq_right h]; exact (U i).one_mem)

@[simp] theorem cut_apply (x : Πʳ i, [G i, U i]) (s : Finset ι) (i : ι) :
    cut x s i = if i ∈ s then x i else 1 := rfl

theorem cut_insert (x : Πʳ i, [G i, U i]) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    cut x (insert i s) = mulSingle U i (x i) * cut x s := by
  ext j
  by_cases h : j = i
  · subst j
    simp [hi]
  · simp [h]

variable [∀ i, TopologicalSpace (G i)]

/-- Work inside a single principal stage containing the entire net. -/
theorem tendsto_cut (x : Πʳ i, [G i, U i]) :
    Tendsto (cut x) atTop (𝓝 x) := by
  let S : Set ι := {i | x i ∈ U i}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr x.2
  let a : Πʳ i, [G i, U i]_[𝓟 S] :=
    RestrictedProduct.mk x (eventually_principal.mpr fun _ hi => hi)
  let b : Finset ι → Πʳ i, [G i, U i]_[𝓟 S] := fun s =>
    RestrictedProduct.mk (cut x s) (eventually_principal.mpr (by
      intro i hi
      change x i ∈ U i at hi
      by_cases h : i ∈ s
      · rw [cut_apply, ite_eq_left h]; exact hi
      · rw [cut_apply, ite_eq_right h]; exact (U i).one_mem))
  have hb : Tendsto b atTop (𝓝 a) := by
    apply (isEmbedding_coe_of_principal.isInducing.tendsto_nhds_iff).mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    have hi := Finset.singleton_subset_iff.mp hs
    change x i = if i ∈ s then x i else 1
    simp [hi]
  exact ((continuous_inclusion hS).tendsto a).comp hb

/-- A single continuous character is trivial on a restricted-product point
once it kills all its one-place components. -/
theorem restricted_product_kernel {D : Type*} [Monoid D] [TopologicalSpace D] [T2Space D]
    (f : (Πʳ i, [G i, U i]) →* D) (hf : Continuous f) (x : Πʳ i, [G i, U i])
    (hx : ∀ i, f (mulSingle U i (x i)) = 1) : f x = 1 := by
  have h : ∀ s : Finset ι, f (cut x s) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : cut x ∅ = 1 := by ext i; simp
      exact h0 ▸ map_one f
    | @insert i s hi ih => rw [cut_insert x hi, map_mul, hx i, ih, one_mul]
  have hc : Tendsto (f ∘ cut x) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun s => (h s).symm)
  exact tendsto_nhds_unique ((hf.tendsto x).comp (tendsto_cut x)) hc

end TorusReuse
#print axioms TorusReuse.cut_apply
#print axioms TorusReuse.cut_insert
#print axioms TorusReuse.tendsto_cut
#print axioms TorusReuse.restricted_product_kernel
