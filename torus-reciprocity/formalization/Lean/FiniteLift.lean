import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.DVRAlgebraMapMemSeparable
import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.IsGaloisGroup.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup

open IsLocalRing IsDedekindDomain
open AlgebraicCurves.Valuations.Proofs.ValuationSubring_isDiscreteValuationRing_of_forall_algebraMap_mem_of_isSeparable.EmbCountDvr
open scoped Pointwise
namespace TorusNyll
set_option maxHeartbeats 800000

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (R : ValuationSubring K) [IsDiscreteValuationRing R] [Finite (ResidueField R)]
  [Algebra R L] [IsScalarTower R K L]
  (W : ValuationSubring L)

/-- A finite-layer lift in an arbitrary Galois extension, including ramified
places. This concerns a residue automorphism, not an abelian reciprocity law. -/
theorem finite_lift (h : Over R W) :
    ∃ σ : Gal(L/K), ∀ x ∈ W,
      W.valuation (σ x - x ^ Nat.card (ResidueField R)) < 1 := by
  let S := integralClosure R L
  let _ : IsFractionRing S L := isFractionRing_integralClosure K
  let _ : IsDedekindDomain S := isDedekindDomain_integralClosure K
  let _ : Module.Finite R S := finite_integralClosure K
  let _ : IsGaloisGroup Gal(L/K) R S := IsGaloisGroup.of_isFractionRing Gal(L/K) R S K L
  let Q : Ideal S := center W h.mem
  let _ : Q.IsPrime := center_isPrime W h.mem
  have hQ : Q.under R = maximalIdeal R := by
    ext r
    rw [Ideal.under, Ideal.mem_comap]
    exact (mem_center_iff W h.mem _).trans (h.nonunit_iff r)
  let _ : Finite (R ⧸ Q.under R) := by
    rw [hQ]
    exact ‹Finite (ResidueField R)›
  let _ : Module.Finite (R ⧸ Q.under R) (S ⧸ Q) :=
    Module.Finite.of_restrictScalars_finite R _ _
  let _ : Finite (S ⧸ Q) := Module.finite_of_finite (R ⧸ Q.under R)
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant R Gal(L/K) Q
  let q := Nat.card (ResidueField R)
  have hgood (s : S) : W.valuation (σ s.val - s.val ^ q) < 1 := by
    have h1 : σ • s - s ^ Nat.card (R ⧸ Q.under R) ∈ Q := hσ s
    rw [hQ] at h1
    exact W.mem_nonunits_iff.mp ((mem_center_iff W h.mem _).mp h1)
  refine ⟨σ,?_⟩
  intro x hx
  have hx' : x ∈ HeightOneSpectrum.valuationSubringAtPrime L (vOf K W h) := by
    rw [valuationSubringAtCenter_eq K W h]
    exact hx
  obtain ⟨a,b,hb,e⟩ := hx'
  have hb' : b.val ∈ W := mem_of_mem_integralClosure W h.mem b.property
  have hv : W.valuation b.val = 1 := by
    refine le_antisymm ((W.valuation_le_one_iff _).mpr hb') ?_
    rw [← not_lt, ← W.mem_nonunits_iff, ← mem_center_iff W h.mem b]
    exact hb
  have hb0 : b.val ≠ 0 := fun h0 => one_ne_zero (hv.symm.trans (by rw [h0,map_zero]))
  have hxmul : x*b.val = a.val := by
    change x = a.val * b.val⁻¹ at e
    rw [← div_eq_mul_inv] at e
    exact (eq_div_iff hb0).mp e
  have hbq : W.valuation (b.val ^ q) = 1 := by rw [map_pow,hv,one_pow]
  have hσb : W.valuation (σ b.val) = 1 :=
    (W.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq (hgood b) hbq.symm)).trans hbq
  have h1 := hgood a
  rw [← hxmul, map_mul, mul_pow] at h1
  have h2 : W.valuation (x^q * σ b.val - x^q * b.val^q) < 1 := by
    rw [← mul_sub, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
      (pow_le_one₀ zero_le ((W.valuation_le_one_iff _).mpr hx))) (hgood b)
  have e' := W.valuation.map_sub_lt h1 h2
  rw [sub_sub_sub_cancel_right, ← sub_mul, map_mul, hσb, mul_one] at e'
  exact e'

omit [Algebra R L] [IsScalarTower R K L] in
/-- Only the restriction of valuations and finite residue hypotheses are needed. -/
theorem finite_lift_comap (he : W.comap (algebraMap K L) = R) :
    ∃ σ : Gal(L/K), ∀ x ∈ W,
      W.valuation (σ x - x ^ Nat.card (ResidueField R)) < 1 := by
  let _ : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  let _ : IsScalarTower R K L := .of_algebraMap_eq (fun _ => rfl)
  refine finite_lift K L R W ⟨?_,?_⟩
  · intro r
    change algebraMap K L r.val ∈ W
    rw [← ValuationSubring.mem_comap, he]
    exact r.property
  · intro r
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    change algebraMap K L r.val ∈ W.nonunits ↔ r.val ∈ R.nonunits
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
      map_eq_zero, ← map_inv₀, ← ValuationSubring.mem_comap, he]

end TorusNyll
#print axioms IsArithFrobAt.exists_of_isInvariant
#print axioms AlgebraicCurves.Valuations.Proofs.ValuationSubring_isDiscreteValuationRing_of_forall_algebraMap_mem_of_isSeparable.EmbCountDvr.valuationSubringAtCenter_eq
#print axioms TorusNyll.finite_lift
#print axioms TorusNyll.finite_lift_comap
