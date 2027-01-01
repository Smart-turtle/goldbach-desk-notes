import TransferCompat

/-!
The explicit relation between transfer and the norm on the splitting module,
including the exact error for a chain with nonzero boundary. The lattice
is the first tensor factor, matching the convention in barTensor.
-/
open scoped TensorProduct
open TensorProduct
namespace TorusReuse

variable {W Q Y B C I : Type*} [Group W] [Group Q]
    [AddCommGroup Y] [AddCommGroup B] [AddCommGroup C]

/-- The crossed map β applied to the two decompositions of s(r)g. -/
theorem section_defect (q : W →* Q) (s : Q → W) (hs : ∀ r, q (s r) = r)
    (A : Q → B →ₗ[ℤ] B) (h1 : ∀ b, A 1 b = b) (β : W → B)
    (hβ : ∀ a b, β (a*b) = β a + A (q a) (β b))
    (i : C →ₗ[ℤ] B) (code : W → C)
    (hk : ∀ u, q u = 1 → β u = i (code u)) (r : Q) (g : W) :
    A r (β g) = (i (code (schreier q s r g)) + β (s (r*q g))) - β (s r) := by
  have h := hβ (schreier q s r g) (s (r*q g))
  have hsg : schreier q s r g * s (r*q g) = s r * g := by simp [schreier, mul_assoc]
  have hz := schreier_in_kernel q s hs r g
  rw [hsg, hβ, hs, hk _ hz, hz, h1] at h
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h)

variable [Fintype Q]

/-- Right translation of the index is also where the inverse enters the
lattice action in the bar boundary. -/
theorem reindex_section (L : Q → Y →ₗ[ℤ] Y)
    (hL : ∀ a b y, L (a*b) y = L a (L b y)) (b : Q → B) (t : Q) (y : Y) :
    (∑ r : Q, L r y ⊗ₜ[ℤ] b (r*t)) =
      ∑ r : Q, L r (L t⁻¹ y) ⊗ₜ[ℤ] b r := by
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight t)]
  apply Finset.sum_congr rfl
  intro r _
  change L r y ⊗ₜ[ℤ] b (r*t) = L (r*t) (L t⁻¹ y) ⊗ₜ[ℤ] b (r*t)
  rw [← hL, mul_inv_cancel_right]

/-- The norm before passing to coinvariants. -/
def chainNorm (L : Q → Y →ₗ[ℤ] Y) (A : Q → B →ₗ[ℤ] B) (z : Y ⊗[ℤ] B) : Y ⊗[ℤ] B :=
  ∑ r : Q, TensorProduct.map (L r) (A r) z

theorem norm_transfer_defect (a : Finset I) (q : W →* Q) (s : Q → W) (hs : ∀ r, q (s r) = r)
    (A : Q → B →ₗ[ℤ] B) (h1 : ∀ b, A 1 b = b) (β : W → B)
    (hβ : ∀ g k, β (g*k) = β g + A (q g) (β k))
    (i : C →ₗ[ℤ] B) (code : W → C)
    (hk : ∀ u, q u = 1 → β u = i (code u))
    (L : Q → Y →ₗ[ℤ] Y) (hL : ∀ g k z, L (g*k) z = L g (L k z))
    (y : I → Y) (g : I → W) :
    chainNorm L A (∑ j ∈ a, y j ⊗ₜ[ℤ] β (g j)) =
      TensorProduct.map (LinearMap.id : Y →ₗ[ℤ] Y) i
        (barTensor a q s (fun r => L r) code y g) +
      ∑ r : Q, L r (∑ j ∈ a, (L (q (g j))⁻¹ (y j) - y j)) ⊗ₜ[ℤ] β (s r) := by
  have step : (∑ r : Q, ∑ j ∈ a, L r (y j) ⊗ₜ[ℤ] β (s (r * q (g j)))) =
      ∑ r : Q, ∑ j ∈ a, L r (L (q (g j))⁻¹ (y j)) ⊗ₜ[ℤ] β (s r) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := a)]
    apply Finset.sum_congr rfl
    intro j _
    exact reindex_section L hL (fun r => β (s r)) (q (g j)) (y j)
  simp only [chainNorm, barTensor, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    section_defect q s hs A h1 β hβ i code hk, tmul_sub, tmul_add, TensorProduct.sum_tmul,
    map_sub, sub_tmul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [step, add_sub_assoc]

theorem norm_transfer_cycle (a : Finset I) (q : W →* Q) (s : Q → W) (hs : ∀ r, q (s r) = r)
    (A : Q → B →ₗ[ℤ] B) (h1 : ∀ b, A 1 b = b) (β : W → B)
    (hβ : ∀ g k, β (g*k) = β g + A (q g) (β k))
    (i : C →ₗ[ℤ] B) (code : W → C)
    (hk : ∀ u, q u = 1 → β u = i (code u))
    (L : Q → Y →ₗ[ℤ] Y) (hL : ∀ g k z, L (g*k) z = L g (L k z))
    (y : I → Y) (g : I → W)
    (cycle : ∑ j ∈ a, (L (q (g j))⁻¹ (y j) - y j) = 0) :
    chainNorm L A (∑ j ∈ a, y j ⊗ₜ[ℤ] β (g j)) =
      TensorProduct.map (LinearMap.id : Y →ₗ[ℤ] Y) i
        (barTensor a q s (fun r => L r) code y g) := by
  rw [norm_transfer_defect a q s hs A h1 β hβ i code hk L hL y g, cycle]
  simp

end TorusReuse
#print axioms TorusReuse.section_defect
#print axioms TorusReuse.reindex_section
#print axioms TorusReuse.norm_transfer_defect
#print axioms TorusReuse.norm_transfer_cycle
