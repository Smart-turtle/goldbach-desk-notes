import Formula

/-!
For an exact extension the explicit Schreier transfer is itself a crossed
parameter. No normalized section and no choices of roots of group orders
are needed.
-/
open CategoryTheory MonoidalCategory TateCohomology groupCohomology TensorProduct
open scoped TensorProduct
namespace TorusCFT
noncomputable section

variable {G E : Type} [Group G] [Group E]
  {C : Rep.{0} ℤ G} {q : cocycles₂ C} (P : Presentation C q E)
set_option maxHeartbeats 1700000

def Exact : Prop :=
  Function.Injective P.i ∧ ∀ u, P.proj u = 1 → ∃ a, P.i a = u

variable (h : Exact P)

def first (h : Exact P) (u : E) : C.V :=
  (h.2 (u * (P.s (P.proj u))⁻¹)
    (by rw [map_mul, map_inv, P.proj_section, mul_inv_cancel])).choose

include h in
theorem decompose (u : E) : P.i (first P h u) * P.s (P.proj u) = u := by
  have e : P.i (first P h u) = u * (P.s (P.proj u))⁻¹ :=
    (h.2 _ (by rw [map_mul, map_inv, P.proj_section, mul_inv_cancel])).choose_spec
  rw [e, inv_mul_cancel_right]

include h in
theorem first_compose (a : C.V) (t : G) : first P h (P.i a * P.s t) = a := by
  apply h.1
  have e := decompose P h (P.i a * P.s t)
  rw [map_mul, P.proj_kernel, P.proj_section, one_mul] at e
  exact mul_right_cancel e

def schreier (h : Exact P) (r : G) (u : E) : C.V :=
  transportTerm C q r (first P h u) (P.proj u)

include h in
theorem schreier_eq (r : G) (u : E) :
    P.i (schreier P h r u) = P.s r * u * (P.s (r * P.proj u))⁻¹ := by
  rw [schreier, ← transport_identity C q P, decompose P h]

include h in
theorem schreier_mul (r : G) (u v : E) :
    schreier P h r (u*v) = schreier P h r u + schreier P h (r*P.proj u) v := by
  apply h.1
  rw [P.kernel_mul, schreier_eq, schreier_eq, schreier_eq]
  simp [mul_assoc]

attribute [local instance] Fintype.ofFinite
variable [Finite G] (Y : Rep.{0} ℤ G)

abbrev Coefficient (D : Type) [AddCommGroup D] := Y.V →ₗ[ℤ] D

def asCoefficient {D : Type} [AddCommGroup D] (f : Y.V →+ D) : Coefficient Y D :=
  { toFun := f
    map_add' := map_add f
    map_smul' := fun n a => by
      simpa only [RingHom.id_apply, Int.cast_id] using map_intCast_smul f ℤ ℤ n a }

def transferParameter (h : Exact P) (u : E) : Coefficient Y (C ⊗ Y).V :=
  asCoefficient Y <| AddMonoidHom.mk'
    (fun y => transferTerm C Y q (first P h u) (P.proj u) y)
    (fun a b => by simp only [transferTerm, map_add, tmul_add, Finset.sum_add_distrib])

include h in
theorem transferParameter_apply (u : E) (y : Y.V) :
    transferParameter P Y h u y = ∑ r : G, schreier P h r u ⊗ₜ[ℤ] (Y.ρ r y) := rfl

include h in
theorem transferParameter_factor (a : C.V) (t : G) (y : Y.V) :
    transferParameter P Y h (P.i a * P.s t) y = transferTerm C Y q a t y := by
  change transferTerm C Y q (first P h (P.i a * P.s t)) (P.proj (P.i a * P.s t)) y = _
  rw [first_compose, map_mul, P.proj_kernel, P.proj_section, one_mul]

include h in
theorem transfer_crossed : Crossed P Y (transferParameter P Y h) := by
  intro u v y
  rw [transferParameter_apply, transferParameter_apply, transferParameter_apply]
  conv_rhs => rhs; rw [← Equiv.sum_comp (Equiv.mulRight (P.proj u))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [schreier_mul, add_tmul, ← mul_apply_eq_comp, ← map_mul]
  rfl

end
end TorusCFT
#print axioms TorusCFT.decompose
#print axioms TorusCFT.first_compose
#print axioms TorusCFT.schreier_eq
#print axioms TorusCFT.schreier_mul
#print axioms TorusCFT.transferParameter_apply
#print axioms TorusCFT.transferParameter_factor
#print axioms TorusCFT.transfer_crossed
