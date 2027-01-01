import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Group

/-!
The local-to-global double sum for the transfer in Birkbeck, arXiv:1811.04819v2,
Proposition 2.1.1. The two coefficient groups are written additively. No
injectivity of the homomorphism between Weil groups is used.
-/

open scoped TensorProduct
namespace TorusReuse

variable {W V Q D R Y C B : Type*} [Group W] [Group V] [Group Q] [Group D]

/-- Factor of a section under right multiplication by b. -/
def schreier (q : W →* Q) (s : Q → W) (i : Q) (b : W) : W :=
  s i * b * (s (i * q b))⁻¹

theorem schreier_in_kernel (q : W →* Q) (s : Q → W) (hs : ∀ i, q (s i) = i)
    (i : Q) (b : W) : q (schreier q s i b) = 1 := by
  simp [schreier, hs]

theorem schreier_mul (q : W →* Q) (s : Q → W) (i : Q) (b b' : W) :
    schreier q s i (b * b') = schreier q s i b * schreier q s (i * q b) b' := by
  simp only [schreier, map_mul, mul_assoc]
  group

/-- 'e' lists the elements of the quotient by left cosets of the decomposition
subgroup. First lift the coset representative, then the local element. -/
def sectionOfLocal (e : R × D ≃ Q) (t : R → W) (s : D → V) (φ : V →* W)
    (i : Q) : W := t (e.symm i).1 * φ (s (e.symm i).2)

theorem sectionOfLocal_isSection (q : W →* Q) (p : V →* D)
    (φ : V →* W) (j : D →* Q) (hp : ∀ b, q (φ b) = j (p b))
    (e : R × D ≃ Q) (t : R → W) (he : ∀ r d, e (r,d) = q (t r) * j d)
    (s : D → V) (hs : ∀ d, p (s d) = d) (i : Q) :
    q (sectionOfLocal e t s φ i) = i := by
  rw [sectionOfLocal, map_mul, hp, hs, ← he, Prod.mk.eta, e.apply_symm_apply]

theorem schreier_of_local (q : W →* Q) (p : V →* D)
    (φ : V →* W) (j : D →* Q) (hp : ∀ b, q (φ b) = j (p b))
    (e : R × D ≃ Q) (t : R → W) (he : ∀ r d, e (r,d) = q (t r) * j d)
    (s : D → V) (r : R) (d : D) (b : V) :
    schreier q (sectionOfLocal e t s φ) (e (r,d)) (φ b) =
      t r * φ (schreier p s d b) * (t r)⁻¹ := by
  have h : e (r,d) * q (φ b) = e (r,d * p b) := by
    rw [he, he, hp, map_mul, mul_assoc]
  simp only [schreier, h, sectionOfLocal, Equiv.symm_apply_apply, map_mul, map_inv,
    mul_inv_rev, mul_assoc]

variable [AddCommGroup Y] [AddCommGroup C] [AddCommGroup B]

/-- The explicit transfer expression on a finite formal chain. The coefficient
function 'code' is evaluated only on the kernel of q if s is a section. -/
def barTensor [Fintype Q] {I : Type*} (a : Finset I)
    (q : W →* Q) (s : Q → W) (act : Q → Y → Y) (code : W → C)
    (y : I → Y) (b : I → W) : Y ⊗[ℤ] C :=
  ∑ i : Q, ∑ k ∈ a, (act i (y k)) ⊗ₜ[ℤ] code (schreier q s i (b k))

/-- Formula (C). The naturality condition for the coefficient map is only
required on the kernel. In the application, J is the single-place map
followed by transport to the conjugate place, and L is the lattice action. -/
theorem barTensor_local [Fintype Q] [Fintype D] [Fintype R]
    {I : Type*} (a : Finset I)
    (q : W →* Q) (p : V →* D) (φ : V →* W) (j : D →* Q)
    (hp : ∀ b, q (φ b) = j (p b))
    (e : R × D ≃ Q) (t : R → W) (he : ∀ r d, e (r,d) = q (t r) * j d)
    (s : D → V) (hs : ∀ d, p (s d) = d)
    (act : Q → Y → Y) (loc : D → Y → Y) (code : W → C) (enc : V → B)
    (L : R → Y →ₗ[ℤ] Y) (J : R → B →ₗ[ℤ] C)
    (hy : ∀ r d z, act (e (r,d)) z = L r (loc d z))
    (hk : ∀ r u, p u = 1 → code (t r * φ u * (t r)⁻¹) = J r (enc u))
    (y : I → Y) (b : I → V) :
    barTensor a q (sectionOfLocal e t s φ) act code y (φ ∘ b) =
      ∑ r : R, TensorProduct.map (L r) (J r) (barTensor a p s loc enc y b) := by
  unfold barTensor
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply, TensorProduct.map_tmul, hy,
    schreier_of_local q p φ j hp e t he s, hk _ _ (schreier_in_kernel p s hs _ _)]

/-- Passing from the commuting transfer square to its inverses. -/
theorem pairing_restrict {X Xv Z Zv A : Type*}
    (tr : X ≃ Z) (tv : Xv ≃ Zv) (i : Xv → X) (j : Zv → Z)
    (h : ∀ z, tr (i z) = j (tv z)) (χ : X → A) (x : Zv) :
    χ (tr.symm (j x)) = χ (i (tv.symm x)) := by
  have e := h (tv.symm x)
  rw [tv.apply_symm_apply] at e
  rw [← e, tr.symm_apply_apply]

end TorusReuse

#print axioms TorusReuse.schreier_in_kernel
#print axioms TorusReuse.schreier_mul
#print axioms TorusReuse.sectionOfLocal_isSection
#print axioms TorusReuse.schreier_of_local
#print axioms TorusReuse.barTensor_local
#print axioms TorusReuse.pairing_restrict
