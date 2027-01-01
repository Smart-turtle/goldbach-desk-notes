import H1Pairing
import Onto
import Schreier

/-!
Explicit transfer on Mathlib's first group homology. Injectivity is tested
by a single universal crossed parameter. Surjectivity follows from the
norm lift and recovery of the boundary. The source group may be infinite.
-/
open CategoryTheory MonoidalCategory TateCohomology groupHomology
namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite
variable {G E : Type} [Group G] [Group E] [Finite G]
  {C : Rep.{0} ℤ G} {q : groupCohomology.cocycles₂ C}
  (P : Presentation C q E) (Y : Rep.{0} ℤ G)
set_option maxHeartbeats 2100000
set_option maxRecDepth 3600

def rawTransfer (h : Exact P) : H1 (Rep.res P.proj Y) →+ (C ⊗ Y).V :=
  homologyEval P Y (transferParameter P Y h) (transfer_crossed P h Y)

variable (h : Exact P)
include h in
theorem rawTransfer_apply (z : cycles₁ (Rep.res P.proj Y)) :
    rawTransfer P Y h (H1π (Rep.res P.proj Y) z) =
      ∑ u ∈ z.val.support, transferTerm C Y q (first P h u) (P.proj u) (z.val u) := by
  rw [rawTransfer, homologyEval_apply, chainEval_sum]
  rfl

omit [Finite G] in
theorem cycle_from_terms {I : Type} (S : Finset I) (a : I → C.V)
    (t : I → G) (y : I → Y.V) (hz : ∑ j ∈ S, (Y.ρ (t j)⁻¹ (y j) - y j) = 0) :
    (∑ j ∈ S, Finsupp.single (P.i (a j) * P.s (t j)) (y j)) ∈
      cycles₁ (Rep.res P.proj Y) := by
  change d₁₀ (Rep.res P.proj Y) (∑ j ∈ S, Finsupp.single (P.i (a j) * P.s (t j)) (y j)) = 0
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro j _
  rw [d₁₀_single, res_inv, map_mul, P.proj_kernel, P.proj_section, one_mul]

variable [DecidableEq G] [Module.Free ℤ Y.V]

include h in
theorem rawTransfer_lands (x : H1 (Rep.res P.proj Y)) :
    rawTransfer P Y h x ∈ (C ⊗ Y).ρ.invariants := by
  refine H1_induction_on x ?_
  intro z
  rw [rawTransfer_apply]
  exact transfer_invariant C Y q z.val.support (first P h) P.proj z.val
    ((cycle_iff P Y z.val).mp z.property)

def transferH1 (h : Exact P) : H1 (Rep.res P.proj Y) →+ (C ⊗ Y).ρ.invariants :=
  (rawTransfer P Y h).codRestrict (C ⊗ Y).ρ.invariants (rawTransfer_lands P Y h)

include h in
theorem transferH1_apply (z : cycles₁ (Rep.res P.proj Y)) :
    (transferH1 P Y h (H1π (Rep.res P.proj Y) z)).val =
      ∑ u ∈ z.val.support, transferTerm C Y q (first P h u) (P.proj u) (z.val u) :=
  rawTransfer_apply P Y h z

variable [IsIso (normCoinvariantsToInvariants (SplittingModule C q ⊗ Y))]

include h in
theorem transferH1_surjective : Function.Surjective (transferH1 P Y h) := by
  intro x
  obtain ⟨I,hI,a,t,y,hz,hx⟩ := transfer_onto C Y q x
  let z : cycles₁ (Rep.res P.proj Y) :=
    ⟨_,cycle_from_terms P Y Finset.univ a t y hz⟩
  refine ⟨H1π (Rep.res P.proj Y) z, Subtype.ext ?_⟩
  change rawTransfer P Y h _ = _
  rw [rawTransfer, homologyEval_apply, hx]
  change chainEval Y (transferParameter P Y h)
    (∑ j : I, Finsupp.single (P.i (a j) * P.s (t j)) (y j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [chainEval_single, transferParameter_factor]

include h in
theorem pairing_transfer {D : Type} [AddCommGroup D] (c : E → Y.V →ₗ[ℤ] D)
    (hc : Crossed P Y c) (x : H1 (Rep.res P.proj Y)) :
    (invariantPairing P Y c hc).hom (transferH1 P Y h x) = homologyEval P Y c hc x := by
  refine H1_induction_on x ?_
  intro z
  rw [pairing_cycle P Y c hc z.val.support (first P h) P.proj z.val
    ((cycle_iff P Y z.val).mp z.property) _ (transferH1_apply P Y h z)]
  rw [homologyEval_apply, chainEval_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [decompose]

include h in
theorem transferH1_injective : Function.Injective (transferH1 P Y h) := by
  intro x y hxy
  have e : transferH1 P Y h (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  apply sub_eq_zero.mp
  apply (homology_detected P Y _).mp
  rw [← pairing_transfer P Y h, e, map_zero]

/-- The algebraic transfer isomorphism for an exact presentation with
invertible splitting norm. No topology is imposed on either side here. -/
def transferEquiv (h : Exact P) : H1 (Rep.res P.proj Y) ≃+ (C ⊗ Y).ρ.invariants :=
  AddEquiv.ofBijective (transferH1 P Y h)
    ⟨transferH1_injective P Y h,transferH1_surjective P Y h⟩

include h in
theorem character_formula {D : Type} [AddCommGroup D] (c : E → Y.V →ₗ[ℤ] D)
    (hc : Crossed P Y c) (x : (C ⊗ Y).ρ.invariants) :
    (invariantPairing P Y c hc).hom x =
      homologyEval P Y c hc ((transferEquiv P Y h).symm x) := by
  have he := pairing_transfer P Y h c hc ((transferEquiv P Y h).symm x)
  have e : transferH1 P Y h ((transferEquiv P Y h).symm x) = x :=
    (transferEquiv P Y h).apply_symm_apply x
  rw [e] at he
  exact he

end
end TorusCFT

#print axioms groupHomology.H1π_eq_zero_iff
#print axioms TorusCFT.rawTransfer_apply
#print axioms TorusCFT.cycle_from_terms
#print axioms TorusCFT.rawTransfer_lands
#print axioms TorusCFT.transferH1_apply
#print axioms TorusCFT.transferH1_surjective
#print axioms TorusCFT.pairing_transfer
#print axioms TorusCFT.transferH1_injective
#print axioms TorusCFT.transferEquiv
#print axioms TorusCFT.character_formula
