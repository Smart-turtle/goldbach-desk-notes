import Universal

/-!
Evaluation of a crossed parameter on Mathlib's first homology group, using
the actual epimorphism from cycles and its kernel theorem.
-/
open CategoryTheory groupHomology
namespace TorusCFT
noncomputable section
variable {G E D : Type} [Group G] [Group E] {C : Rep ℤ G} {q : groupCohomology.cocycles₂ C}
  (P : Presentation C q E) (Y : Rep ℤ G)
  [AddCommGroup D] (c : E → Y.V →ₗ[ℤ] D)
set_option maxHeartbeats 1700000

theorem homology_eval_exists (hc : Crossed P Y c) :
    ∃! φ : H1 (Rep.res P.proj Y) →+ D,
      ∀ z : cycles₁ (Rep.res P.proj Y),
        φ (H1π (Rep.res P.proj Y) z) = chainEval Y c z.val := by
  let A := Rep.res P.proj Y
  have surj : Function.Surjective (H1π A).hom :=
    (ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance
  let pick := fun x => (surj x).choose
  let f := fun x => chainEval Y c (pick x).val
  have hf (z : cycles₁ A) : f ((H1π A).hom z) = chainEval Y c z.val := by
    have he : H1π A (pick ((H1π A).hom z)) = H1π A z := (surj _).choose_spec
    have hz := chainEval_boundary P Y c hc _ ((H1π_eq_iff _ _).mp he)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hadd (x y) : f (x + y) = f x + f y := by
    obtain ⟨z,rfl⟩ := surj x
    obtain ⟨w,rfl⟩ := surj y
    rw [← map_add, hf, hf, hf, Submodule.coe_add, map_add]
  refine ⟨AddMonoidHom.mk' f hadd, hf, ?_⟩
  intro g hg
  ext x
  obtain ⟨z,rfl⟩ := surj x
  exact (hg z).trans (hf z).symm

def homologyEval (hc : Crossed P Y c) :
    H1 (Rep.res P.proj Y) →+ D :=
  (homology_eval_exists P Y c hc).exists.choose

theorem homologyEval_apply (hc : Crossed P Y c) (z : cycles₁ (Rep.res P.proj Y)) :
    homologyEval P Y c hc (H1π (Rep.res P.proj Y) z) = chainEval Y c z.val :=
  (homology_eval_exists P Y c hc).exists.choose_spec z

theorem homology_detected (x : H1 (Rep.res P.proj Y)) :
    homologyEval P Y (barParameter P Y) (bar_crossed P Y) x = 0 ↔ x = 0 := by
  induction x using H1_induction_on with
  | _ z =>
    rw [homologyEval_apply, chainEval_universal, classMap_zero_iff, H1π_eq_zero_iff]

end
end TorusCFT
#print axioms TorusCFT.homology_eval_exists
#print axioms TorusCFT.homologyEval_apply
#print axioms TorusCFT.homology_detected
