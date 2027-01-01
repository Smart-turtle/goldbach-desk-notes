import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.SplittingModule
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.Tactic.Abel

/-!
Construct the functional on the actual CFT splitting module. Inputs are the
restriction to the kernel and the values on a section. They satisfy precisely
the two compatibility identities obtained from the crossed homomorphism law.
The second identity also handles non-normalized representatives.
-/
open CategoryTheory MonoidalCategory TateCohomology groupCohomology
open scoped TensorProduct

namespace TorusCFT
variable {G : Type} [Group G] [DecidableEq G]
variable (C Y : Rep ℤ G) (q : cocycles₂ C)
variable {D : Type} [AddCommGroup D]
variable (ρ : C.V →ₗ[ℤ] Y.V →ₗ[ℤ] D) (f : G → Y.V →ₗ[ℤ] D)

/-- The relation on the chosen representatives. -/
def SectionLaw : Prop :=
  ∀ a b : G, ∀ y : Y.V, f a (Y.ρ a y) + f b y =
    ρ (q.val (a,b)) (Y.ρ a y) + f (a*b) (Y.ρ a y)

noncomputable def coefficient : SplittingCarrier C →ₗ[ℤ] Y.V →ₗ[ℤ] D :=
  ρ.comp (LinearMap.fst ℤ C.V ({g : G // g ≠ 1} →₀ ℤ)) +
    (Finsupp.linearCombination ℤ (fun g : {g : G // g ≠ 1} => f g.val)).comp
      (LinearMap.snd ℤ C.V ({g : G // g ≠ 1} →₀ ℤ))

omit [DecidableEq G] in
@[simp] theorem coefficient_inl (x : C.V) : coefficient C Y ρ f (x, 0) = ρ x := by
  simp [coefficient]

omit [DecidableEq G] in
@[simp] theorem coefficient_single (t : {g : G // g ≠ 1}) :
    coefficient C Y ρ f (0, Finsupp.single t 1) = f t.val := by
  simp [coefficient, Finsupp.linearCombination_single]

theorem coefficient_on_section (h : SectionLaw C Y q ρ f) (t : G) :
    coefficient C Y ρ f (bElt C q t) = f t := by
  by_cases ht : t = 1
  · subst t
    have he : ρ (q.val (1,1)) = f 1 := by
      ext y
      have e := h 1 1 y
      simp only [map_one, one_apply_eq_self, one_mul] at e
      exact (add_right_cancel e).symm
    simp [bElt]
    exact he
  · simp [bElt, ht]

variable (hr : ∀ a : G, ∀ x : C.V, ∀ y : Y.V, ρ (C.ρ a x) (Y.ρ a y) = ρ x y)
variable (hs : SectionLaw C Y q ρ f)
include hr hs in
theorem coefficient_invariant (a : G) (z : SplittingCarrier C) (y : Y.V) :
    coefficient C Y ρ f (splittingRhoMap C q a z) (Y.ρ a y) =
      coefficient C Y ρ f z y := by
  have e : ((coefficient C Y ρ f).flip (Y.ρ a y)).comp (splittingRhoMap C q a) =
      (coefficient C Y ρ f).flip y := by
    refine splitting_ext' C (fun x => ?_) (fun t => ?_)
    · simp only [LinearMap.comp_apply, LinearMap.flip_apply, splittingRhoMap_inl,
        coefficient_inl, hr]
    · simp only [LinearMap.comp_apply, LinearMap.flip_apply, splittingRhoMap_single,
        map_add, map_sub,
        coefficient_on_section C Y q ρ f hs, coefficient_inl, coefficient_single]
      have h := hs a t.val y
      calc
        _ = (ρ (q.val (a, t.val)) (Y.ρ a y) + f (a*t.val) (Y.ρ a y)) -
          f a (Y.ρ a y) := by abel
        _ = _ := by rw [← h]; abel
  exact DFunLike.congr_fun e z

noncomputable def tensorFunctional : (SplittingModule C q ⊗ Y).V →ₗ[ℤ] D :=
  TensorProduct.lift (coefficient C Y ρ f)

include hr hs in
theorem tensorFunctional_invariant (a : G) :
    (tensorFunctional C Y q ρ f).comp ((SplittingModule C q ⊗ Y).ρ a) =
      tensorFunctional C Y q ρ f := by
  change (TensorProduct.lift (coefficient C Y ρ f)).comp
    (TensorProduct.map (splittingRhoMap C q a) (Y.ρ a)) = TensorProduct.lift (coefficient C Y ρ f)
  apply TensorProduct.ext'
  intro z y
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul]
  exact coefficient_invariant C Y q ρ f hr hs a z y

/-- The functional λ on coinvariants in the norm construction. -/
noncomputable def coinvariantFunctional
    (hr : ∀ a : G, ∀ x : C.V, ∀ y : Y.V, ρ (C.ρ a x) (Y.ρ a y) = ρ x y)
    (hs : SectionLaw C Y q ρ f) :
    (Rep.coinvariantsFunctor ℤ G).obj (SplittingModule C q ⊗ Y) ⟶ ModuleCat.of ℤ D :=
  ModuleCat.ofHom <| Representation.Coinvariants.lift (SplittingModule C q ⊗ Y).ρ
    (tensorFunctional C Y q ρ f) (tensorFunctional_invariant C Y q ρ f hr hs)

include hr hs in
theorem coinvariantFunctional_value (a : C.V) (g : G) (y : Y.V) :
    (coinvariantFunctional C Y q ρ f hr hs).hom
      (Representation.Coinvariants.mk (SplittingModule C q ⊗ Y).ρ
        (((a, 0) + bElt C q g) ⊗ₜ[ℤ] y)) = ρ a y + f g y := by
  change Representation.Coinvariants.lift (SplittingModule C q ⊗ Y).ρ
    (tensorFunctional C Y q ρ f) (tensorFunctional_invariant C Y q ρ f hr hs)
    (Representation.Coinvariants.mk _ _) = _
  rw [Representation.Coinvariants.lift_mk]
  change (TensorProduct.lift (coefficient C Y ρ f)) (((a, 0) + bElt C q g) ⊗ₜ[ℤ] y) = _
  rw [TensorProduct.lift.tmul, map_add, LinearMap.add_apply,
    coefficient_inl, coefficient_on_section C Y q ρ f hs]

end TorusCFT

#print axioms TorusCFT.coefficient_inl
#print axioms TorusCFT.coefficient_single
#print axioms TorusCFT.coefficient_on_section
#print axioms TorusCFT.coefficient_invariant
#print axioms TorusCFT.tensorFunctional_invariant
#print axioms TorusCFT.coinvariantFunctional
#print axioms TorusCFT.coinvariantFunctional_value
