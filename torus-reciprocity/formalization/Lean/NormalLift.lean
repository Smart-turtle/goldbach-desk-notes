import FiniteLift
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

/-!
Pass from finite Galois layers to a normal algebraic extension, without
assuming that the latter is separable. In particular it may be the actual
algebraic closure over a function field in positive characteristic.
-/
open IsLocalRing Set Topology Filter
open scoped Pointwise
namespace TorusNyll

set_option maxHeartbeats 800000

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  (R : ValuationSubring K) [IsDiscreteValuationRing R] [Finite (ResidueField R)]
  (W : ValuationSubring E)

theorem strict_comap {L : Type} [Field L] (f : L →+* E) (x : L) :
    (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

/-- Every congruence on the image of a fixed algebraic element cuts out
a closed subset for the Krull topology. -/
theorem condition_closed [Algebra.IsAlgebraic K E] (x : E) (C : Set E) :
    IsClosed {σ : Gal(E/K) | σ x ∈ C} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro σ hσ
  have h1 := (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds
    (show (1 : Gal(E/K)) ∈ MulAction.stabilizer Gal(E/K) x from Subgroup.one_mem _)
  have hc : Continuous (fun τ : Gal(E/K) => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h0 : ∀ᶠ τ : Gal(E/K) in 𝓝 σ, σ⁻¹ * τ ∈ MulAction.stabilizer Gal(E/K) x :=
    (hc.tendsto' σ 1 (inv_mul_cancel σ)).eventually h1
  filter_upwards [h0] with τ hτ
  have e : τ x = σ x := by
    have e' := MulAction.mem_stabilizer_iff.mp hτ
    rw [mul_smul, inv_smul_eq_iff] at e'
    exact e'
  change τ x ∉ C
  rw [e]
  exact hσ

/-- Compactness supplies one lift for all elements of the valuation ring. -/
theorem galois_lift [IsGalois K E] (he : W.comap (algebraMap K E) = R) :
    ∃ σ : Gal(E/K), ∀ x ∈ W, W.valuation (σ x - x^Nat.card (ResidueField R)) < 1 := by
  let q := Nat.card (ResidueField R)
  let S (x : W) : Set Gal(E/K) := {σ | W.valuation (σ x.val - x.val^q) < 1}
  have hclosed (x : W) : IsClosed (S x) :=
    condition_closed x.val {z | W.valuation (z - x.val^q) < 1}
  have hfin (s : Finset W) : (Set.univ ∩ ⋂ x ∈ s, S x).Nonempty := by
    let t : Set E := Subtype.val '' (s : Set W)
    let _ : Finite t := (s.finite_toSet.image Subtype.val).to_subtype
    let M := (FiniteGaloisIntermediateField.adjoin K t).toIntermediateField
    let _ : FiniteDimensional K M := (FiniteGaloisIntermediateField.adjoin K t).finiteDimensional
    let _ : IsGalois K M := (FiniteGaloisIntermediateField.adjoin K t).isGalois
    let φ := algebraMap M E
    have hr : (W.comap φ).comap (algebraMap K M) = R := by
      rw [ValuationSubring.comap_comap]
      exact he
    obtain ⟨g,hg⟩ := finite_lift_comap K M R (W.comap φ) hr
    refine ⟨g.liftNormal E, Set.mem_univ _, Set.mem_iInter₂.mpr ?_⟩
    intro x hx
    have hm : x.val ∈ M := FiniteGaloisIntermediateField.subset_adjoin K t ⟨x,hx,rfl⟩
    let y : M := ⟨x.val,hm⟩
    have h := (strict_comap W φ _).mp (hg y x.property)
    rw [map_sub, map_pow] at h
    change W.valuation (g.liftNormal E (algebraMap M E y) - φ y^q) < 1
    rw [g.liftNormal_commutes]
    exact h
  obtain ⟨σ,_,hσ⟩ := isCompact_univ.inter_iInter_nonempty S hclosed hfin
  exact ⟨σ, fun x hx => Set.mem_iInter.mp hσ ⟨x,hx⟩⟩

/-- Purely inseparable powers remove the separability hypothesis. -/
theorem normal_lift (p : ℕ) [Fact p.Prime] [CharP K p] [Normal K E]
    (he : W.comap (algebraMap K E) = R) :
    ∃ σ : Gal(E/K), ∀ x ∈ W, W.valuation (σ x - x^Nat.card (ResidueField R)) < 1 := by
  let L := separableClosure K E
  let φ := algebraMap L E
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hr : (W.comap φ).comap (algebraMap K L) = R := by
    rw [ValuationSubring.comap_comap]
    exact he
  obtain ⟨g,hg⟩ := galois_lift R (W.comap φ) hr
  refine ⟨g.liftNormal E, ?_⟩
  intro x hx
  obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem L p x
  have hym : y ∈ W.comap φ := by
    rw [ValuationSubring.mem_comap]
    change algebraMap L E y ∈ W
    rw [hy]
    exact W.pow_mem hx _
  have h := (strict_comap W φ _).mp (hg y hym)
  rw [map_sub, map_pow, show φ (g y) = g.liftNormal E (algebraMap L E y)
    from (g.liftNormal_commutes E y).symm, show φ y = _ from hy, map_pow,
    pow_right_comm x, ← sub_pow_char_pow, map_pow] at h
  by_contra! hn
  exact h.not_ge (one_le_pow₀ hn)

theorem geometric_of_arithmetic {q : ℕ} (hq : 0 < q) (σ : Gal(E/K))
    (hs : ∀ x ∈ W, W.valuation (σ x - x^q) < 1) :
    ∃ γ : W.decompositionSubgroup K, ∀ x : W,
      W.valuation ((γ⁻¹).val x.val - x.val^q) < 1 := by
  have hiff (x : E) : σ x ∈ W ↔ x ∈ W := by
    constructor
    · intro h
      by_contra hn
      have h0 : x ≠ 0 := fun e => hn (e.symm ▸ W.zero_mem)
      have hi : W.valuation x⁻¹ < 1 := W.mem_nonunits_iff.mp
        (W.inv_mem_nonunits_iff.mpr (.inr hn))
      have hv := W.valuation.map_add (σ x⁻¹ - (x⁻¹)^q) ((x⁻¹)^q)
      rw [sub_add_cancel] at hv
      have hh := hv.trans_lt (max_lt (hs _ ((W.valuation_le_one_iff _).mp hi.le)) (by
        rw [map_pow]; exact pow_lt_one₀ zero_le hi hq.ne'))
      rw [map_inv₀, ← W.mem_nonunits_iff, W.inv_mem_nonunits_iff] at hh
      exact hh.elim (map_ne_zero σ |>.mpr h0) (fun h' => h' h)
    · intro h
      have hv := W.valuation.map_add (σ x - x^q) (x^q)
      rw [sub_add_cancel] at hv
      refine (W.valuation_le_one_iff _).mp (hv.trans (max_le (hs x h).le ?_))
      rw [map_pow]
      exact pow_le_one₀ zero_le ((W.valuation_le_one_iff _).mpr h)
  have hm : σ⁻¹ ∈ W.decompositionSubgroup K := by
    rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    exact hiff x
  refine ⟨⟨σ⁻¹,hm⟩, ?_⟩
  intro x
  change W.valuation ((σ⁻¹)⁻¹ x.val - x.val^q) < 1
  rw [inv_inv]
  exact hs _ x.property

theorem geometric_lift (p : ℕ) [Fact p.Prime] [CharP K p] [Normal K E]
    (he : W.comap (algebraMap K E) = R) :
    ∃ γ : W.decompositionSubgroup K, ∀ x : W,
      W.valuation ((γ⁻¹).val x.val - x.val^Nat.card (ResidueField R)) < 1 := by
  obtain ⟨σ,hσ⟩ := normal_lift R W p he
  exact geometric_of_arithmetic W Nat.card_pos σ hσ

end TorusNyll
#print axioms TorusNyll.strict_comap
#print axioms TorusNyll.condition_closed
#print axioms TorusNyll.galois_lift
#print axioms TorusNyll.normal_lift
#print axioms TorusNyll.geometric_of_arithmetic
#print axioms TorusNyll.geometric_lift
