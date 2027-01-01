import Parameter
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
A universal crossed parameter with values in 1-chains modulo 2-boundaries.
It is defined on every group element, even when its single symbol is not
a cycle. The subgroup of cycles in this quotient detects actual H₁ classes.
-/
open CategoryTheory groupCohomology groupHomology
namespace TorusCFT
noncomputable section
variable {G E : Type} [Group G] [Group E] {C : Rep ℤ G} {q : cocycles₂ C}
  (P : Presentation C q E) (Y : Rep ℤ G)
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200

theorem res_inv (u : E) (y : Y.V) :
    (Rep.res P.proj Y).ρ u⁻¹ y = Y.ρ (P.proj u)⁻¹ y := by
  change Y.ρ (P.proj u⁻¹) y = _
  rw [map_inv]

theorem boundary_symbol (u v : E) (y : Y.V) :
    d₂₁ (Rep.res P.proj Y) (Finsupp.single (u,v) y) =
      Finsupp.single v (Y.ρ (P.proj u)⁻¹ y) - Finsupp.single (u*v) y +
        Finsupp.single u y := by
  rw [d₂₁_single, res_inv]

theorem cycle_iff (z : E →₀ Y.V) :
    z ∈ cycles₁ (Rep.res P.proj Y) ↔
      (∑ u ∈ z.support, (Y.ρ (P.proj u)⁻¹ (z u) - z u)) = 0 := by
  rw [mem_cycles₁_iff]
  have h : z.sum (fun u a => (Rep.res P.proj Y).ρ u⁻¹ a) =
      z.sum (fun u a => Y.ρ (P.proj u)⁻¹ a) :=
    Finset.sum_congr rfl (fun u _ => res_inv P Y u (z u))
  rw [h, Finset.sum_sub_distrib, sub_eq_zero]
  rfl

abbrev ChainClass {R : Type} [CommRing R] (A : Rep.{0} R E) :=
  (E →₀ A) ⧸ boundaries₁ A

def classMap {R : Type} [CommRing R] (A : Rep.{0} R E) :
    (E →₀ A) →+ ChainClass A := (boundaries₁ A).mkQ.toAddMonoidHom

theorem classMap_zero_iff {R : Type} [CommRing R] (A : Rep.{0} R E) (z : E →₀ A) :
    classMap A z = 0 ↔ z ∈ boundaries₁ A := by
  change (boundaries₁ A).mkQ z = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

abbrev BarQuotient := ChainClass (Rep.res P.proj Y)

def barParameter (u : E) : Y.V →ₗ[ℤ] BarQuotient P Y :=
  let f : Y.V →+ BarQuotient P Y :=
    AddMonoidHom.mk' (fun y => classMap (Rep.res P.proj Y) (Finsupp.single u y))
      (fun a b => by rw [Finsupp.single_add, map_add])
  { toFun := f
    map_add' := map_add f
    map_smul' := fun n a => by
      simpa only [RingHom.id_apply, Int.cast_id] using map_intCast_smul f ℤ ℤ n a }

theorem barParameter_apply (u : E) (y : Y.V) :
    barParameter P Y u y = classMap (Rep.res P.proj Y) (Finsupp.single u y) := rfl

theorem bar_crossed : Crossed P Y (barParameter P Y) := by
  intro u v y
  let b := classMap (Rep.res P.proj Y)
  have hz : b (d₂₁ (Rep.res P.proj Y) (Finsupp.single (u,v) (Y.ρ (P.proj u) y))) = 0 := by
    apply (classMap_zero_iff _ _).mpr
    exact ⟨_,rfl⟩
  rw [boundary_symbol, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self, map_add, map_sub] at hz
  simp only [barParameter_apply]
  change b _ = b _ + b _
  symm
  exact sub_eq_zero.mp (by rw [← hz]; abel)

variable {D : Type} [AddCommGroup D] (c : E → Y.V →ₗ[ℤ] D)
def chainEval : (E →₀ Y.V) →+ D :=
  Finsupp.liftAddHom (fun u => (c u).toAddMonoidHom)

omit [Group E] in
theorem chainEval_single (u : E) (y : Y.V) :
    chainEval Y c (Finsupp.single u y) = c u y := by
  rw [chainEval, Finsupp.liftAddHom_apply, Finsupp.sum_single_index]
  · rfl
  · exact map_zero _

omit [Group E] in
theorem chainEval_sum (z : E →₀ Y.V) :
    chainEval Y c z = ∑ u ∈ z.support, c u (z u) := rfl

theorem chainEval_universal (z : E →₀ Y.V) :
    chainEval Y (barParameter P Y) z = classMap (Rep.res P.proj Y) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | single u y => rw [chainEval_single, barParameter_apply]
  | add v w hv hw => rw [map_add, map_add, hv, hw]

theorem crossed_at (hc : Crossed P Y c) (u v : E) (y : Y.V) :
    c (u*v) y = c u y + c v (Y.ρ (P.proj u)⁻¹ y) := by
  have h := hc u v (Y.ρ (P.proj u)⁻¹ y)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact h

theorem chainEval_boundary (hc : Crossed P Y c) (z : E →₀ Y.V)
    (hz : z ∈ boundaries₁ (Rep.res P.proj Y)) : chainEval Y c z = 0 := by
  obtain ⟨w,rfl⟩ := hz
  change chainEval Y c (d₂₁ (Rep.res P.proj Y) w) = 0
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | single p y =>
    rcases p with ⟨u,v⟩
    rw [boundary_symbol, map_add, map_sub, chainEval_single, chainEval_single, chainEval_single,
      crossed_at P Y c hc]
    abel

end
end TorusCFT

#print axioms TorusCFT.res_inv
#print axioms TorusCFT.boundary_symbol
#print axioms TorusCFT.cycle_iff
#print axioms TorusCFT.classMap_zero_iff
#print axioms TorusCFT.barParameter_apply
#print axioms TorusCFT.bar_crossed
#print axioms TorusCFT.chainEval_single
#print axioms TorusCFT.chainEval_sum
#print axioms TorusCFT.chainEval_universal
#print axioms TorusCFT.crossed_at
#print axioms TorusCFT.chainEval_boundary
