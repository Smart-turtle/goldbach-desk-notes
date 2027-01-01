import Restriction
import CFT.RepresentationTheory.Homological.TateCohomology.ExtensionClassification

/-!
Apply the transfer theorem to the actual CFT topological extension object.
Exactness, the factor system and a normalized section are supplied by the
library. The class condition, stated in H², is independent of that section.
-/
open CategoryTheory MonoidalCategory TateCohomology groupCohomology
open TateCohomology.TopologicalGroupExtension

namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite
variable {G E : Type} [Group G] [TopologicalSpace G]
  {C : Rep.{0} ℤ G} [TopologicalSpace C] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (S : TopologicalGroupExtension C E)
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200

def fromSection (s : S.ContinuousNormalizedSection) :
    Presentation C (cocycleOfSection s) E where
  proj := S.toGroupExtension.rightHom
  i := fun a => S.toGroupExtension.inl (Multiplicative.ofAdd a)
  s := secFun s
  kernel_mul := fun a b => by rw [ofAdd_add, map_mul]
  proj_kernel := fun a => S.toGroupExtension.rightHom_inl _
  proj_section := fun g => s.toSection.rightInverse_rightHom g
  conjugation := fun g a => by rw [inl_rho_sec s g a, inv_mul_cancel_right]
  factor := fun g t => by
    rw [cocycles₂.val_eq_coe, inl_cocycleOfSection]
    exact (inv_mul_cancel_right _ _).symm

theorem fromSection_exact (s : S.ContinuousNormalizedSection) : Exact (fromSection S s) := by
  refine ⟨fun _ _ he => Multiplicative.ofAdd.injective (S.toGroupExtension.inl_injective he),?_⟩
  intro e he
  have hr : e ∈ S.toGroupExtension.inl.range := by
    rw [S.toGroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]; exact he
  obtain ⟨a,ha⟩ := hr
  exact ⟨a.toAdd,ha⟩

variable [Finite G] [DiscreteTopology G]

def fixedSection : S.ContinuousNormalizedSection :=
  Classical.choice (nonempty_continuousNormalizedSection_of_finite_group S)

def extensionClass : H2 C := cohomologyClass (fixedSection S)

theorem extensionClass_eq (s : S.ContinuousNormalizedSection) :
    extensionClass S = (H2π C).hom (cocycleOfSection s) :=
  cohomologyClass_eq _ _

/-- It is enough to check the H² class on the given extension. -/
def FundamentalExtension : Prop :=
  IsFundamentalClass C ((tateCohomologyIsoGroupCohomology C 2).inv.hom (extensionClass S))

theorem fundamental_of_section (h : FundamentalExtension S)
    (s : S.ContinuousNormalizedSection) :
    IsFundamentalClass C (tateClassOfCocycle C (cocycleOfSection s)) := by
  rw [tateClassOfCocycle, ← extensionClass_eq S s]
  exact h

variable (Y : Rep.{0} ℤ G) [Module.Free ℤ Y.V]

theorem extension_transfer (hC : IsClassModule C) (h : FundamentalExtension S) :
    ∃! T : groupHomology.H1 (Rep.res S.toGroupExtension.rightHom Y) ≃+ (C ⊗ Y).ρ.invariants,
      TransferLaw (fromSection S (fixedSection S)) Y (fromSection_exact S (fixedSection S)) T :=
  class_transfer (fromSection S (fixedSection S)) Y (fromSection_exact S (fixedSection S))
    hC (fundamental_of_section S h _)

end
end TorusCFT
#print axioms TateCohomology.TopologicalGroupExtension.cohomologyClass_eq
#print axioms TateCohomology.TopologicalGroupExtension.nonempty_continuousNormalizedSection_of_finite_group
#print axioms TorusCFT.fromSection
#print axioms TorusCFT.fromSection_exact
#print axioms TorusCFT.extensionClass_eq
#print axioms TorusCFT.fundamental_of_section
#print axioms TorusCFT.extension_transfer
