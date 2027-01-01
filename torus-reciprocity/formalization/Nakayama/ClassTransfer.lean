import H1Transfer

/-!
The complete algebraic transfer theorem for an exact extension representing
a fundamental class. It includes a simultaneous statement for arbitrary
additive targets. Continuity and the arithmetic identification of an input
extension are separate issues.
-/
open CategoryTheory MonoidalCategory TateCohomology groupHomology
open scoped TensorProduct
namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite
variable {G E : Type} [Group G] [Group E] [Finite G]
  {C : Rep.{0} ℤ G} {q : groupCohomology.cocycles₂ C}
  (P : Presentation C q E) (Y : Rep.{0} ℤ G)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-- The classical degree-one transfer, not merely an abstract group
isomorphism. The first factor is s(r) u s(r proj(u))⁻¹ in C. -/
def TransferLaw (h : Exact P)
    (T : H1 (Rep.res P.proj Y) ≃+ (C ⊗ Y).ρ.invariants) : Prop :=
  ∀ z : cycles₁ (Rep.res P.proj Y), (T (H1π (Rep.res P.proj Y) z)).val =
    ∑ u ∈ z.val.support, ∑ r : G, schreier P h r u ⊗ₜ[ℤ] (Y.ρ r (z.val u))

variable (h : Exact P)
include h in
theorem transfer_unique (S T : H1 (Rep.res P.proj Y) ≃+ (C ⊗ Y).ρ.invariants)
    (hS : TransferLaw P Y h S) (hT : TransferLaw P Y h T) : S = T := by
  apply AddEquiv.ext
  intro x
  refine H1_induction_on x ?_
  intro z
  exact Subtype.ext ((hS z).trans (hT z).symm)

variable [Module.Free ℤ Y.V]

include h in
/-- Supply the norm isomorphism by the pinned CFT Tate–Nakayama theorem. -/
theorem class_transfer (hC : IsClassModule C)
    (hq : IsFundamentalClass C (tateClassOfCocycle C q)) :
    ∃! T : H1 (Rep.res P.proj Y) ≃+ (C ⊗ Y).ρ.invariants, TransferLaw P Y h T := by
  classical
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : IsTopologicalGroup G := inferInstance
  let _ := splitting_norm C q Y hC hq
  have e : TransferLaw P Y h (transferEquiv P Y h) := fun z => transferH1_apply P Y h z
  exact ⟨transferEquiv P Y h, e, fun S hS => transfer_unique P Y h S _ hS e⟩

include h in
theorem class_character {D : Type} [AddCommGroup D]
    (hC : IsClassModule C) (hq : IsFundamentalClass C (tateClassOfCocycle C q))
    (c : E → Y.V →ₗ[ℤ] D) (hc : Crossed P Y c) :
    ∃! χ : (C ⊗ Y).ρ.invariants →+ D,
      ∀ (z : cycles₁ (Rep.res P.proj Y)) (x : (C ⊗ Y).ρ.invariants),
        x.val = (∑ u ∈ z.val.support, ∑ r : G, schreier P h r u ⊗ₜ[ℤ] (Y.ρ r (z.val u))) →
        χ x = ∑ u ∈ z.val.support, c u (z.val u) := by
  obtain ⟨T,hT,_⟩ := class_transfer P Y h hC hq
  let χ := (homologyEval P Y c hc).comp T.symm.toAddMonoidHom
  have rule (z : cycles₁ (Rep.res P.proj Y)) :
      χ (T (H1π (Rep.res P.proj Y) z)) = ∑ u ∈ z.val.support, c u (z.val u) := by
    change homologyEval P Y c hc (T.symm (T _)) = _
    rw [T.symm_apply_apply, homologyEval_apply, chainEval_sum]
  refine ⟨χ,?_,?_⟩
  · intro z x hx
    have e : x = T (H1π (Rep.res P.proj Y) z) := Subtype.ext (hx.trans (hT z).symm)
    rw [e, rule]
  · intro χ' hχ'
    ext x
    obtain ⟨u,rfl⟩ := T.surjective x
    refine H1_induction_on u ?_
    intro z
    exact (hχ' z _ (hT z)).trans (rule z).symm

end
end TorusCFT
#print axioms TorusCFT.transfer_unique
#print axioms TorusCFT.class_transfer
#print axioms TorusCFT.class_character
