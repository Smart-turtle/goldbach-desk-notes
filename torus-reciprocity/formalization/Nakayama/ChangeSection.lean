import Schreier

/-!
Changing a Schreier section alters the transfer expression by a linear
function of the chain boundary. The formula also applies when the replacement
section is only used on the image of a local subgroup.
-/
open CategoryTheory MonoidalCategory groupCohomology TensorProduct
open scoped TensorProduct
namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite
variable {G E : Type} [Group G] [Group E] [Finite G] {C : Rep.{0} ℤ G}
  {q : cocycles₂ C} (P : Presentation C q E) (Y : Rep.{0} ℤ G)
  (h : Exact P)
set_option maxHeartbeats 1700000

def compensator (C Y : Rep.{0} ℤ G) (a : G → C.V) :
    Y.V →+ (C ⊗ Y).V :=
  AddMonoidHom.mk' (fun y => ∑ r : G, a r ⊗ₜ[ℤ] Y.ρ r y)
    fun x y => by simp only [map_add, tmul_add, Finset.sum_add_distrib]

theorem compensator_translate (a : G → C.V) (t : G) (y : Y.V) :
    (∑ r : G, a (r*t) ⊗ₜ[ℤ] Y.ρ r y) = compensator C Y a (Y.ρ t⁻¹ y) := by
  change _ = ∑ r : G, a r ⊗ₜ[ℤ] Y.ρ r (Y.ρ t⁻¹ y)
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight t)]
  apply Finset.sum_congr rfl
  intro r _
  change _ = a (r*t) ⊗ₜ[ℤ] Y.ρ (r*t) (Y.ρ t⁻¹ y)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_right]

omit [Finite G] in
include h in
theorem schreier_change (s : G → E) (hs : ∀ r, P.proj (s r) = r)
    (u : E) (r : G) (b : C.V)
    (hb : P.i b = s r * u * (s (r * P.proj u))⁻¹) :
    b = first P h (s r) + schreier P h r u - first P h (s (r * P.proj u)) := by
  have e (g : G) : P.i (first P h (s g)) = s g * (P.s g)⁻¹ := by
    have he := decompose P h (s g)
    rw [hs] at he
    exact (eq_mul_inv_iff_mul_eq).mpr he
  apply eq_sub_iff_add_eq.mpr
  apply h.1
  rw [P.kernel_mul, P.kernel_mul, hb, e, e, schreier_eq]
  simp [mul_assoc]

include h in
theorem transfer_change (s : G → E) (hs : ∀ r, P.proj (s r) = r)
    (u : E) (y : Y.V) (b : G → C.V)
    (hb : ∀ r, P.i (b r) = s r * u * (s (r * P.proj u))⁻¹) :
    (∑ r : G, b r ⊗ₜ[ℤ] Y.ρ r y) =
      transferParameter P Y h u y -
      compensator C Y (fun r => first P h (s r)) (Y.ρ (P.proj u)⁻¹ y - y) := by
  rw [map_sub, ← compensator_translate, transferParameter_apply]
  have ee : (∑ r : G, b r ⊗ₜ[ℤ] Y.ρ r y) =
      (∑ r : G, (first P h (s r) + schreier P h r u -
        first P h (s (r * P.proj u))) ⊗ₜ[ℤ] Y.ρ r y) :=
    Finset.sum_congr rfl fun r _ => by rw [schreier_change P h s hs u r (b r) (hb r)]
  rw [ee]
  simp only [sub_tmul, add_tmul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change _ = _ - (_ - ∑ r : G, first P h (s r) ⊗ₜ[ℤ] Y.ρ r y)
  abel

include h in
theorem transfer_section_independent {I : Type} (S : Finset I)
    (s : G → E) (hs : ∀ r, P.proj (s r) = r)
    (u : I → E) (y : I → Y.V) (b : G → I → C.V)
    (hb : ∀ r i, P.i (b r i) = s r * u i * (s (r * P.proj (u i)))⁻¹)
    (hz : ∑ i ∈ S, (Y.ρ (P.proj (u i))⁻¹ (y i) - y i) = 0) :
    (∑ i ∈ S, ∑ r : G, b r i ⊗ₜ[ℤ] Y.ρ r (y i)) =
      ∑ i ∈ S, transferParameter P Y h (u i) (y i) := by
  have he (i : I) := transfer_change P Y h s hs (u i) (y i) (fun r => b r i) (fun r => hb r i)
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← map_sum, hz, map_zero, sub_zero]

end
end TorusCFT

#print axioms TorusCFT.compensator_translate
#print axioms TorusCFT.schreier_change
#print axioms TorusCFT.transfer_change
#print axioms TorusCFT.transfer_section_independent
