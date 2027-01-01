import NormalLift
import FrozenFrob
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
The frozen question quantifies over all DVR valuation subrings, not a
preselected set of places, and permits every prolongation to the algebraic
closure. This file checks both quantifiers in the Mathlib version of the
question.
-/
namespace TorusNyll

variable (p : ℕ) [Fact p.Prime]
  {K : Type} [Field K] [Algebra (RatFunc (ZMod p)) K] [FunctionField (ZMod p) K]
  (R : ValuationSubring K) [IsDiscreteValuationRing R]

include p in
theorem finite_dvr_residue : Finite (IsLocalRing.ResidueField R) := by
  let _ : Algebra (ZMod p) K := ((algebraMap (RatFunc (ZMod p)) K).comp
    (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  let _ : IsScalarTower (ZMod p) (RatFunc (ZMod p)) K :=
    .of_algebraMap_eq (fun _ => rfl)
  have hmem (b : ZMod p) : algebraMap (ZMod p) K b ∈ R := by
    apply TorusFrob.const_mem (p := p) R
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    rw [pow_one, ← map_pow, ZMod.pow_card]
  have hne : R ≠ ⊤ := by
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have h : π.val ∈ R.nonunits := R.coe_mem_nonunits_iff.mpr hπ.not_isUnit
    have h0 : π.val ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
    have hi := (R.mem_nonunits_iff_or.mp h).resolve_left h0
    intro e
    have hz (x : K) : x ∈ R := by
      rw [e]
      exact ValuationSubring.mem_top _
    exact hi (hz _)
  let v : AlgebraicCurve.Place (ZMod p) K := ⟨R,hmem,hne,inferInstance⟩
  exact FunctionField.finite_residueField (ZMod p) K v

theorem all_lifts_exist {E : Type} [Field E] [Algebra K E] [Normal K E]
    (W : ValuationSubring E) (he : W.comap (algebraMap K E) = R) :
    ∃ γ : W.decompositionSubgroup K, TorusFrob.frob R W γ ∧ γ.val ∈ TorusFrob.weil p := by
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
  let _ := finite_dvr_residue p R
  obtain ⟨γ,h⟩ := geometric_lift R W p he
  exact ⟨γ,h,TorusFrob.frob_in_weil R W γ h⟩

/-- Exactly the geometric lift condition of the question at every place,
without even requiring that the place be good for the parameters. -/
theorem at_every_place
    (W : {v : ValuationSubring K // IsDiscreteValuationRing v} →
      ValuationSubring (AlgebraicClosure K))
    (hW : ∀ v, (W v).comap (algebraMap K (AlgebraicClosure K)) = v.val) :
    ∀ v, ∃ γ : (W v).decompositionSubgroup K,
      (∀ x : W v, (W v).valuation ((γ⁻¹).val x.val -
        x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1) ∧
      γ.val ∈ TorusFrob.weil p := by
  intro v
  let _ : IsDiscreteValuationRing v.val := v.property
  exact all_lifts_exist p v.val (W v) (hW v)

end TorusNyll
#print axioms FunctionField.finite_residueField
#print axioms TorusNyll.finite_dvr_residue
#print axioms TorusNyll.all_lifts_exist
#print axioms TorusNyll.at_every_place
