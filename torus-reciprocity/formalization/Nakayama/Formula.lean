import Parameter
import CftBridge

/-!
Formula for the norm on the actual splitting module. Neither the section nor
the representative of the two-cocycle is required to be normalized.
The right translation r ↦ r*t produces t⁻¹ on the input lattice vector.
-/
open CategoryTheory MonoidalCategory TateCohomology groupCohomology
open scoped TensorProduct
open TensorProduct
namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite
variable {G : Type} [Group G] [DecidableEq G] [Finite G]
  (C Y : Rep ℤ G) (q : cocycles₂ C)
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

/-- The class in C of s(r) i(a) s(t) s(rt)⁻¹. -/
def transportTerm (r : G) (a : C.V) (t : G) : C.V :=
  C.ρ r a + q.val (r,t)

omit [DecidableEq G] [Finite G] in
theorem transport_identity {E : Type} [Group E] (P : Presentation C q E)
    (r : G) (a : C.V) (t : G) :
    P.s r * (P.i a * P.s t) * (P.s (r*t))⁻¹ = P.i (transportTerm C q r a t) := by
  rw [← mul_assoc (P.s r), P.conjugation, mul_assoc (P.i _), P.factor,
    ← mul_assoc (P.i _), mul_inv_cancel_right, transportTerm, P.kernel_mul]

def transferTerm (a : C.V) (t : G) (y : Y.V) : (C ⊗ Y).V :=
  ∑ r : G, transportTerm C q r a t ⊗ₜ[ℤ] (Y.ρ r y)

def sectionSum (y : Y.V) : (SplittingModule C q ⊗ Y).V :=
  ∑ r : G, bElt C q r ⊗ₜ[ℤ] Y.ρ r y

def symbol (a : C.V) (t : G) (y : Y.V) : (SplittingModule C q ⊗ Y).V :=
  ((a,0) + bElt C q t) ⊗ₜ[ℤ] y

theorem translate_section (t : G) (y : Y.V) :
    (∑ r : G, bElt C q (r*t) ⊗ₜ[ℤ] Y.ρ r y) = sectionSum C Y q (Y.ρ t⁻¹ y) := by
  unfold sectionSum
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight t)]
  apply Finset.sum_congr rfl
  intro r _
  change _ = bElt C q (r*t) ⊗ₜ[ℤ] Y.ρ (r*t) (Y.ρ t⁻¹ y)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_right]

omit [Finite G] in
theorem incl_tensor (x : C.V) (y : Y.V) :
    ((splittingIncl C q ⊗ₘ 𝟙 Y).hom (x ⊗ₜ[ℤ] y) : (SplittingModule C q ⊗ Y).V) =
    (x,0) ⊗ₜ[ℤ] y := by
  change TensorProduct.map (splittingInclMap' C) (LinearMap.id : Y.V →ₗ[ℤ] Y.V)
    (x ⊗ₜ[ℤ] y) = _
  rw [TensorProduct.map_tmul]
  rfl

omit [Finite G] in
theorem translate_symbol (a : C.V) (t r : G) (y : Y.V) :
    (SplittingModule C q ⊗ Y).ρ r (symbol C Y q a t y) =
    (transportTerm C q r a t,0) ⊗ₜ[ℤ] Y.ρ r y +
    bElt C q (r*t) ⊗ₜ[ℤ] Y.ρ r y - bElt C q r ⊗ₜ[ℤ] Y.ρ r y := by
  change TensorProduct.map (splittingRhoMap C q r) (Y.ρ r)
    (((a,0) + bElt C q t) ⊗ₜ[ℤ] y) = _
  rw [TensorProduct.map_tmul, map_add, splittingRhoMap_inl, splittingRhoMap_bElt,
    ← add_tmul, ← sub_tmul]
  congr 1
  have hm : ((transportTerm C q r a t,0) : SplittingCarrier C) =
      (C.ρ r a,0) + (q.val (r,t),0) := by simp [transportTerm]
  rw [hm]
  abel

theorem norm_symbol_defect (a : C.V) (t : G) (y : Y.V) :
    (SplittingModule C q ⊗ Y).ρ.norm (symbol C Y q a t y) =
      (splittingIncl C q ⊗ₘ 𝟙 Y).hom (transferTerm C Y q a t y) +
        sectionSum C Y q (Y.ρ t⁻¹ y) - sectionSum C Y q y := by
  rw [Representation.norm, LinearMap.sum_apply, transferTerm, map_sum,
    ← translate_section]
  simp only [sectionSum, translate_symbol, incl_tensor, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

theorem norm_symbol (a : C.V) (t : G) (y : Y.V) (hy : Y.ρ t y = y) :
    (SplittingModule C q ⊗ Y).ρ.norm (symbol C Y q a t y) =
      (splittingIncl C q ⊗ₘ 𝟙 Y).hom (transferTerm C Y q a t y) := by
  have h : Y.ρ t⁻¹ y = y := by
    calc
      _ = Y.ρ t⁻¹ (Y.ρ t y) := by rw [hy]
      _ = _ := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  rw [norm_symbol_defect, h, add_sub_cancel_right]

/-- The remaining section terms sum to a single linear function of the
bar boundary. This statement also applies to non-cycles. -/
theorem norm_chain_defect {I : Type} (S : Finset I) (a : I → C.V)
    (t : I → G) (y : I → Y.V) :
    (SplittingModule C q ⊗ Y).ρ.norm (∑ j ∈ S, symbol C Y q (a j) (t j) (y j)) =
      (splittingIncl C q ⊗ₘ 𝟙 Y).hom (∑ j ∈ S, transferTerm C Y q (a j) (t j) (y j)) +
      sectionSum C Y q (∑ j ∈ S, (Y.ρ (t j)⁻¹ (y j) - y j)) := by
  have h : sectionSum C Y q (∑ j ∈ S, (Y.ρ (t j)⁻¹ (y j) - y j)) =
      ∑ j ∈ S, (sectionSum C Y q (Y.ρ (t j)⁻¹ (y j)) - sectionSum C Y q (y j)) := by
    simp only [sectionSum, map_sum, map_sub, tmul_sum, tmul_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [h, map_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [norm_symbol_defect, add_sub_assoc]

theorem norm_chain {I : Type} (S : Finset I) (a : I → C.V)
    (t : I → G) (y : I → Y.V)
    (cycle : ∑ j ∈ S, (Y.ρ (t j)⁻¹ (y j) - y j) = 0) :
    (SplittingModule C q ⊗ Y).ρ.norm (∑ j ∈ S, symbol C Y q (a j) (t j) (y j)) =
      (splittingIncl C q ⊗ₘ 𝟙 Y).hom (∑ j ∈ S, transferTerm C Y q (a j) (t j) (y j)) := by
  rw [norm_chain_defect, cycle]
  simp [sectionSum]

end
end TorusCFT

#print axioms TorusCFT.transport_identity
#print axioms TorusCFT.translate_section
#print axioms TorusCFT.incl_tensor
#print axioms TorusCFT.translate_symbol
#print axioms TorusCFT.norm_symbol_defect
#print axioms TorusCFT.norm_symbol

#print axioms TorusCFT.norm_chain_defect
#print axioms TorusCFT.norm_chain
