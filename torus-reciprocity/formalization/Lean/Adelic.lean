import Uniformizer
import RestrictedKernel
import ValueRange
import ValuedBox
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Choose

/-!
A direct bridge from the subgroup defined in the question to Mathlib's
restricted product. We keep the product of unit groups at each place.
-/
noncomputable section
open Set Filter Topology RestrictedProduct

namespace TorusPoints
variable {P F E M : Type} [Field F] [Field E] [Algebra F E]
  [AddCommGroup M] [Module ℤ M]
variable (L : IntermediateField F E) (a : (E ≃ₐ[F] E) →* (M ≃ₗ[ℤ] M))
  (W : P → ValuationSubring E)

def localUnits (v : P) : Subgroup (localGroup L a W v) where
  carrier := {x | integral W v x.val}
  one_mem' := by intro m; simp
  mul_mem' := by
    intro x y hx hy m
    change Valued.v (R := K W v) (x.val m * y.val m).val = 1
    rw [Units.val_mul, map_mul, hx m, hy m, one_mul]
  inv_mem' := by
    intro x hx m
    change Valued.v (R := K W v) ((x.val m)⁻¹).val = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, hx m, inv_one]

abbrev RP := Πʳ v, [localGroup L a W v, localUnits L a W v]

def adelicEquiv : adeles L a W ≃* RP L a W where
  toFun x := RestrictedProduct.mk (fun v => ⟨x.val v, x.property.1 v⟩)
    (eventually_cofinite.mpr x.property.2)
  invFun x := ⟨fun v => (x v).val, (fun v => (x v).property), eventually_cofinite.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem adelicEquiv_apply (x : adeles L a W) (v : P) :
    (adelicEquiv L a W x v).val = x.val v := rfl

variable [DecidableEq P]

theorem adelicEquiv_single (x : adeles L a W) (v : P) (hoff : ∀ w, w ≠ v → x.val w = 1) :
    adelicEquiv L a W x = mulSingle (localUnits L a W) v (adelicEquiv L a W x v) := by
  apply RestrictedProduct.ext
  intro w
  by_cases h : w = v
  · subst w; rw [mulSingle_eq_same]
  · rw [mulSingle_eq_of_ne _ _ h]
    exact Subtype.ext (hoff w h)

theorem continuous_one_place {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (H : (i : ι) → Subgroup (G i)) (i : ι) :
    Continuous (RestrictedProduct.mulSingle H i) := by
  let S : Set ι := {j | j ≠ i}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr (eventually_cofinite_ne i)
  let b : G i → Πʳ j, [G j, H j]_[𝓟 S] := fun z =>
    RestrictedProduct.mk (Pi.mulSingle i z) (eventually_principal.mpr fun j hj => by
      rw [Pi.mulSingle_eq_of_ne hj]
      exact (H j).one_mem)
  have hb : Continuous b := by
    apply continuous_rng_of_principal_iff_forall.mpr
    intro j
    change Continuous (fun x : G i => Pi.mulSingle i x j)
    by_cases h : j = i
    · subst j
      simp only [Pi.mulSingle_eq_same]
      exact continuous_id
    · simp only [Pi.mulSingle_eq_of_ne h]
      exact continuous_const
  exact (continuous_inclusion hS).comp hb

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP F p]
  [Algebra.IsAlgebraic F E] {k : Type} [NormedField k] [NormedAlgebra ℚ_[l] k]

omit [DecidableEq P] in
/-- The local neighbourhood in the actual completion at an extension of a DVR. -/
theorem completion_box (hne : p ≠ l) (v : P) (R : ValuationSubring F)
    [IsDiscreteValuationRing R] (hR : (W v).comap (algebraMap F E) = R)
    (f : localGroup L a W v →* kˣ) (hf : Continuous f) :
    ∃ N : Set (K W v), IsOpen N ∧ 1 ∈ N ∧
      ∀ x : localGroup L a W v, (∀ m, (x.val m).val ∈ N) → f x = 1 := by
  let _ := TorusValue.prolongation_archimedean R (W v) hR
  let _ : CharP (K W v) p := charP_of_injective_ringHom (placeMap W F v).injective p
  exact TorusReuse.subgroup_valued_box (localGroup L a W v) hne f hf

/-- Simultaneous triviality, directly in the coordinates of the question. -/
theorem adelic_box (hne : p ≠ l) (R : P → ValuationSubring F)
    [∀ v, IsDiscreteValuationRing (R v)] (hR : ∀ v, (W v).comap (algebraMap F E) = R v)
    (U : Set P) (ψ : RP L a W →* kˣ) (hψ : Continuous ψ)
    (hgood : ∀ v ∈ U, ∀ z ∈ localUnits L a W v,
      ψ (mulSingle (localUnits L a W) v z) = 1) :
    ∃ N : ∀ v, Set (K W v), (∀ v, IsOpen (N v) ∧ 1 ∈ N v) ∧
      ∀ x : adeles L a W, (∀ v ∈ U, integral W v (x.val v)) →
        (∀ v ∉ U, ∀ m, (x.val v m).val ∈ N v) → ψ (adelicEquiv L a W x) = 1 := by
  have h (v : P) := completion_box L a W hne v (R v) (hR v)
    (ψ.comp (mulSingleMonoidHom (localUnits L a W) v))
    (hψ.comp (continuous_one_place (localUnits L a W) v))
  choose N ho h1 hN using h
  refine ⟨N, fun v => ⟨ho v,h1 v⟩, ?_⟩
  intro x hx hy
  apply TorusReuse.restricted_product_kernel ψ hψ
  intro v
  by_cases hv : v ∈ U
  · exact hgood v hv _ (hx v hv)
  · exact hN v _ (hy v hv)

end TorusPoints
#print axioms TorusPoints.adelicEquiv
#print axioms TorusPoints.adelicEquiv_apply
#print axioms TorusPoints.adelicEquiv_single
#print axioms TorusPoints.continuous_one_place
#print axioms TorusPoints.completion_box
#print axioms TorusPoints.adelic_box
