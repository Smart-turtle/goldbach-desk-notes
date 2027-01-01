import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

/-!
These definitions follow the quantifiers of the question. No choice of a
preferred lift is needed. Even finiteness of the residue field is forced if a
lift satisfying the given predicate exists, since Nat.card is 0 otherwise.
-/
open IsLocalRing
namespace TorusFrob

variable {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
  (R : ValuationSubring F) (W : ValuationSubring E)

def consts (p : ℕ) (x : E) : Prop := ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x
def weil (p : ℕ) : Set (E ≃ₐ[F] E) :=
  {g | ∃ r : ℕ, (∀ x : E, consts p x → g x = x ^ (p^r)) ∨
                  (∀ x : E, consts p x → (g⁻¹) x = x ^ (p^r))}
def frob (γ : W.decompositionSubgroup F) : Prop :=
  ∀ x : W, W.valuation ((γ⁻¹).val x.val - x.val ^ Nat.card (ResidueField R)) < 1

theorem small_fixed_zero {z : E} {r : ℕ} (hr : 1 < r) (he : z^r = z)
    (hz : W.valuation z < 1) : z = 0 := by
  by_contra h
  have hlt := pow_lt_pow_right_of_lt_one₀ (W.valuation.pos_iff.mpr h) hz hr
  rw [pow_one, ← map_pow, he] at hlt
  exact lt_irrefl _ hlt

theorem const_mem {x : E} (h : consts p x) : x ∈ W := by
  obtain ⟨r,hr,hx⟩ := h
  rw [← W.valuation_le_one_iff]
  by_contra! h
  have hlt := pow_lt_pow_right₀ h (one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne')
  rw [pow_one, ← map_pow, hx] at hlt
  exact lt_irrefl _ hlt

theorem frob_constant [CharP E p] (γ : W.decompositionSubgroup F) (hγ : frob R W γ)
    (x : E) (hx : consts p x) :
    (γ⁻¹).val x = x ^ Nat.card (ResidueField R) := by
  have hv : W.valuation ((γ⁻¹).val x - x ^ Nat.card (ResidueField R)) < 1 :=
    hγ ⟨x,const_mem W hx⟩
  obtain ⟨r,hr,h⟩ := hx
  apply sub_eq_zero.mp
  apply small_fixed_zero W (one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne') _ hv
  rw [sub_pow_char_pow, ← map_pow, pow_right_comm x, h]

theorem finite_of_frob (γ : W.decompositionSubgroup F) (hγ : frob R W γ) :
    Finite (ResidueField R) := by
  by_contra! h
  have h0 := hγ 0
  simp [Nat.card_eq_zero_of_infinite] at h0

theorem frob_in_weil [CharP F p] (γ : W.decompositionSubgroup F) (hγ : frob R W γ) :
    γ.val ∈ weil p := by
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let _ : CharP R p := R.subtype.charP (fun _ _ h => Subtype.ext h) p
  let _ : CharP (ResidueField R) p :=
    CharP.of_ringHom_of_ne_zero (residue R) p (Fact.out : p.Prime).ne_zero
  let _ := finite_of_frob R W γ hγ
  let _ := Fintype.ofFinite (ResidueField R)
  obtain ⟨n,_,hn⟩ := FiniteField.card (ResidueField R) p
  refine ⟨n.val, Or.inr ?_⟩
  intro x hx
  rw [← hn, ← Nat.card_eq_fintype_card]
  exact frob_constant R W γ hγ x hx

theorem frob_residue (γ : W.decompositionSubgroup F) (hγ : frob R W γ)
    (z : ResidueField W) : γ⁻¹ • z = z ^ Nat.card (ResidueField R) := by
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective z
  rw [← IsLocalRing.ResidueField.residue_smul, ← map_pow, ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff, W.valuation_lt_one_iff]
  exact hγ x

theorem two_frob_inertia (γ δ : W.decompositionSubgroup F)
    (hγ : frob R W γ) (hδ : frob R W δ) : γ * δ⁻¹ ∈ W.inertiaSubgroup F := by
  apply MonoidHom.mem_ker.mpr
  apply RingEquiv.ext
  intro z
  change (γ * δ⁻¹) • z = z
  rw [mul_smul, frob_residue R W δ hδ, ← frob_residue R W γ hγ, smul_inv_smul]

theorem two_frob_weil [CharP F p] (γ δ : W.decompositionSubgroup F)
    (hγ : frob R W γ) (hδ : frob R W δ) : (γ * δ⁻¹).val ∈ weil p := by
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  refine ⟨0, Or.inl ?_⟩
  intro x hx
  change γ.val ((δ⁻¹).val x) = _
  rw [frob_constant R W δ hδ x hx, ← frob_constant R W γ hγ x hx,
    pow_zero, pow_one]
  exact AlgEquiv.apply_symm_apply γ.val x

/-- Left multiplication by such an inertia element does not change the
parameter. The coefficient lattice and its action need not be trivial. -/
theorem frob_independent [CharP F p] {M k : Type} [AddCommGroup M] [Module ℤ M] [Field k]
    (a : (E ≃ₐ[F] E) →* (M ≃ₗ[ℤ] M)) (c : (E ≃ₐ[F] E) → (M →+ ℤ) → kˣ)
    (hu : ∀ γ ∈ W.inertiaSubgroup F, a γ.val = 1 ∧ ∀ μ, c γ.val μ = 1)
    (hc : ∀ g ∈ weil p, ∀ h ∈ weil p, ∀ μ,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom))
    (γ δ : W.decompositionSubgroup F) (hγ : frob R W γ) (hδ : frob R W δ) (μ : M →+ ℤ) :
    c γ.val μ = c δ.val μ := by
  obtain ⟨ha,hi⟩ := hu _ (two_frob_inertia R W γ δ hγ hδ)
  have h := hc _ (two_frob_weil R W γ δ hγ hδ) _ (frob_in_weil R W δ hδ) μ
  rw [hi, one_mul, ha, ← Subgroup.coe_mul, inv_mul_cancel_right] at h
  exact h

end TorusFrob
#print axioms TorusFrob.small_fixed_zero
#print axioms TorusFrob.const_mem
#print axioms TorusFrob.frob_constant
#print axioms TorusFrob.finite_of_frob
#print axioms TorusFrob.frob_in_weil
#print axioms TorusFrob.frob_residue
#print axioms TorusFrob.two_frob_inertia
#print axioms TorusFrob.two_frob_weil
#print axioms TorusFrob.frob_independent
