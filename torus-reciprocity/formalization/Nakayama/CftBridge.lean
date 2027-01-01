import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerData
import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTateNakayama
import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.TensorSes

/-!
A direct specialization of the CFT splitting-module theorem to the norm
needed for torus reciprocity. It is conditional on the class module and
fundamental class inputs. The norm is not divided by the finite group order.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory TateCohomology groupCohomology

namespace TorusCFT

attribute [local instance] Fintype.ofFinite

variable {G : Type} [Group G] [Finite G]

theorem norm_of_low_degrees (V : Rep ℤ G)
    (h₁ : IsZero (tateCohomology V (-1))) (h₀ : IsZero (tateCohomology V 0)) :
    IsIso (normCoinvariantsToInvariants V) := by
  let _ : Mono (tateH0Norm V) :=
    Preadditive.mono_of_isZero_kernel _
      (h₁.of_iso (tateCohomologyNegOneIso V).symm)
  let _ : Epi (tateH0Norm V) :=
    Preadditive.epi_of_isZero_cokernel _
      (h₀.of_iso (tateCohomologyIsoNormQuotient V).symm)
  let _ : IsIso (tateH0Norm V) := isIso_of_mono_of_epi _
  have e : normCoinvariantsToInvariants V =
      (groupHomology.H0Iso V).inv ≫ tateH0Norm V ≫ (groupCohomology.H0Iso V).hom := by
    simp [tateH0Norm_eq_H0Iso_comp]
  rw [e]
  infer_instance

variable [DecidableEq G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
variable (C : Rep ℤ G) (c : cocycles₂ C) (Y : Rep ℤ G) [Module.Free ℤ Y.V]

/-- The norm used in the proof, with the lattice as the right tensor factor. -/
theorem splitting_norm (hC : IsClassModule C)
    (hc : IsFundamentalClass C (tateClassOfCocycle C c)) :
    IsIso (normCoinvariantsToInvariants (SplittingModule C c ⊗ Y)) := by
  have h₁ := cohomologicallyTrivial_splittingModule_tensor C c Y hC hc
  have h₂ := groupCohomology.tateTrivial_of_cohomologicallyTrivial _ h₁
  exact norm_of_low_degrees _ (isZero_tateCohomology_of_tateTrivial h₂ (-1))
    (isZero_tateCohomology_of_tateTrivial h₂ 0)

/-- Descent is unique, hence independent of a choice of preimages. -/
theorem splitting_descend (hC : IsClassModule C)
    (hc : IsFundamentalClass C (tateClassOfCocycle C c))
    {D : ModuleCat ℤ}
    (ℓ₀ : (Rep.coinvariantsFunctor ℤ G).obj (SplittingModule C c ⊗ Y) ⟶ D) :
    ∃! χ : ModuleCat.of ℤ (SplittingModule C c ⊗ Y).ρ.invariants ⟶ D,
      normCoinvariantsToInvariants (SplittingModule C c ⊗ Y) ≫ χ = ℓ₀ := by
  let _ := splitting_norm C c Y hC hc
  refine ⟨inv (normCoinvariantsToInvariants (SplittingModule C c ⊗ Y)) ≫ ℓ₀,
    by simp, ?_⟩
  intro g hg
  exact (cancel_epi (normCoinvariantsToInvariants (SplittingModule C c ⊗ Y))).mp
    (by simpa using hg)


/-- From the class module axiom alone one can choose *some* fundamental class.
This does not identify the chosen class with an independently given extension. -/
theorem exists_splitting_norm (hC : IsClassModule C) :
    ∃ u : cocycles₂ C, IsFundamentalClass C (tateClassOfCocycle C u) ∧
      IsIso (normCoinvariantsToInvariants (SplittingModule C u ⊗ Y)) := by
  obtain ⟨u, hu⟩ :=
    ClassFieldTheory.RelativeTateNakayama.exists_fundamentalCocycle_of_isClassModule C hC
  exact ⟨u, hu, splitting_norm C u Y hC hu⟩

/-- On a finite layer of a class formation the abstract inputs above are
supplied by the formation and its chosen generator, not extra hypotheses. -/
theorem formation_norm {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    {A : Rep ℤ P} (fm : ClassFieldTheory.FormationModule A)
    (U : OpenSubgroup P) [(U : Subgroup P).Normal]
    [Finite (P ⧸ (U : Subgroup P))] [DecidableEq (P ⧸ (U : Subgroup P))]
    (M : Rep ℤ (P ⧸ (U : Subgroup P))) [Module.Free ℤ M.V] :
    IsIso (normCoinvariantsToInvariants
      (SplittingModule (Rep.quotientToInvariants A (U : Subgroup P))
        (ClassFieldTheory.fundamentalCocycleLayer fm U) ⊗ M)) := by
  exact splitting_norm _ _ M (fm.isClassModule_fixed U)
    (ClassFieldTheory.fundamentalCocycleLayer_isFundamental fm U)

end TorusCFT

#print axioms TateCohomology.tn_nakayama_tate_tensor
#print axioms TateCohomology.cohomologicallyTrivial_splittingModule_tensor
#print axioms TorusCFT.norm_of_low_degrees
#print axioms TorusCFT.splitting_norm
#print axioms TorusCFT.splitting_descend

#print axioms TorusCFT.exists_splitting_norm
#print axioms TorusCFT.formation_norm
