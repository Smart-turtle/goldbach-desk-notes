import WeilPairing

/-!
Derive the two hypotheses of the splitting-module pairing from a single
crossed homomorphism. A presentation records only the identities actually
used. No normalization of the chosen section at 1 is required. The presentation
is not asserted to exist for a specific arithmetic Weil group in this file.
-/
open CategoryTheory MonoidalCategory TateCohomology groupCohomology
open scoped TensorProduct

namespace TorusCFT
variable {G E : Type} [Group G] [Group E]
  {C Y : Rep ℤ G} {q : cocycles₂ C} {D : Type} [AddCommGroup D]

structure Presentation (C : Rep ℤ G) (q : cocycles₂ C) (E : Type) [Group E] where
  proj : E →* G
  i : C.V → E
  s : G → E
  kernel_mul : ∀ a b, i (a + b) = i a * i b
  proj_kernel : ∀ a, proj (i a) = 1
  proj_section : ∀ g, proj (s g) = g
  conjugation : ∀ g a, s g * i a = i (C.ρ g a) * s g
  factor : ∀ g h, s g * s h = i (q.val (g,h)) * s (g*h)

variable (P : Presentation C q E) (Y : Rep ℤ G) (c : E → Y.V →ₗ[ℤ] D)

/-- The crossed law evaluated on the translate of the input lattice vector. -/
def Crossed : Prop := ∀ u v : E, ∀ y : Y.V,
  c (u*v) (Y.ρ (P.proj u) y) = c u (Y.ρ (P.proj u) y) + c v y

variable (hc : Crossed P Y c)

include hc in
theorem crossed_kernel (a : C.V) (u : E) (y : Y.V) :
    c (P.i a * u) y = c (P.i a) y + c u y := by
  simpa only [P.proj_kernel, map_one, one_apply_eq_self] using hc (P.i a) u y

def onKernel (hc : Crossed P Y c) : C.V →ₗ[ℤ] Y.V →ₗ[ℤ] D :=
  let f : C.V →+ (Y.V →ₗ[ℤ] D) :=
    AddMonoidHom.mk' (fun a => c (P.i a)) fun a b => by
      ext y
      rw [P.kernel_mul, crossed_kernel P Y c hc]
      rfl
  { toFun := f
    map_add' := map_add f
    map_smul' := fun n a => by
      simpa only [RingHom.id_apply, Int.cast_id] using map_intCast_smul f ℤ ℤ n a }

include hc in
theorem onKernel_invariant (g : G) (a : C.V) (y : Y.V) :
    onKernel P Y c hc (C.ρ g a) (Y.ρ g y) = onKernel P Y c hc a y := by
  have h := hc (P.s g) (P.i a) y
  rw [P.proj_section, P.conjugation, crossed_kernel P Y c hc, add_comm (c (P.s g) _)] at h
  exact add_right_cancel h

include hc in
theorem section_law_of_crossed :
    SectionLaw C Y q (onKernel P Y c hc) (fun g => c (P.s g)) := by
  intro g h y
  have e := hc (P.s g) (P.s h) y
  rw [P.proj_section, P.factor, crossed_kernel P Y c hc] at e
  exact e.symm

variable [DecidableEq G]
noncomputable def parameterFunctional (hc : Crossed P Y c) :
    (Rep.coinvariantsFunctor ℤ G).obj (SplittingModule C q ⊗ Y) ⟶ ModuleCat.of ℤ D :=
  coinvariantFunctional C Y q (onKernel P Y c hc) (fun g => c (P.s g))
    (onKernel_invariant P Y c hc) (section_law_of_crossed P Y c hc)

include hc in
theorem parameterFunctional_value (a : C.V) (g : G) (y : Y.V) :
    (parameterFunctional P Y c hc).hom
      (Representation.Coinvariants.mk (SplittingModule C q ⊗ Y).ρ
        (((a,0) + bElt C q g) ⊗ₜ[ℤ] y)) =
        c (P.i a * P.s g) y := by
  unfold parameterFunctional
  rw [coinvariantFunctional_value, crossed_kernel P Y c hc]
  rfl

end TorusCFT

#print axioms TorusCFT.crossed_kernel
#print axioms TorusCFT.onKernel_invariant
#print axioms TorusCFT.section_law_of_crossed
#print axioms TorusCFT.parameterFunctional
#print axioms TorusCFT.parameterFunctional_value
