import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
An arbitrary prolongation of a DVR valuation to an algebraic extension has
an Archimedean value group. The extension may be infinite, inseparable, and
its valuation need not be discrete.
-/
namespace TorusValue

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  (R : ValuationSubring F) (W : ValuationSubring E)
  (hr : W.comap (algebraMap F E) = R)

include hr in
theorem strict_place (x : F) :
    W.valuation (algebraMap F E x) < 1 ↔ R.valuation x < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ← hr, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

include hr in
theorem place_unit (u : Rˣ) :
    W.valuation (algebraMap F E u.val.val) = 1 := by
  apply le_antisymm
  · rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hr]
    exact u.val.prop
  · rw [← not_lt, strict_place R W hr, R.valuation_unit]
    exact lt_irrefl _

variable [IsDiscreteValuationRing R] [Algebra.IsAlgebraic F E]

include hr in
theorem common_powers (π : R) (hπ : Irreducible π) {x : W.ValueGroup} (hx : 1 < x) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x^m =
      (W.valuation (algebraMap F E π.val))⁻¹ ^ n := by
  have hp : 0 < x := zero_lt_one.trans hx
  obtain ⟨y,hy⟩ := W.valuation_surjective x⁻¹
  obtain ⟨m,r,hm,_,he⟩ := W.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) y)
  rw [hy] at he
  have hlt : x⁻¹ ^ m < 1 := pow_lt_one₀ (inv_nonneg.mpr hp.le) ((inv_lt_one₀ hp).mpr hx) hm.ne'
  have hr' : R.valuation r < 1 := (strict_place R W hr r).mp (he ▸ hlt)
  let z : R := ⟨r, (R.valuation_le_one_iff _).mp hr'.le⟩
  have hz : z ≠ 0 := by
    intro h
    have h0 : r = 0 := congrArg Subtype.val h
    rw [h0, map_zero, map_zero] at he
    exact (pow_ne_zero _ (inv_ne_zero hp.ne')) he
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hπ
  have hu' : r = u.val.val * π.val ^ n := congrArg Subtype.val hu
  rw [hu', map_mul, map_pow, map_mul, map_pow, place_unit R W hr u, one_mul] at he
  have hn : n ≠ 0 := by
    intro h
    rw [h, pow_zero] at he
    exact hlt.ne he
  refine ⟨m,n,hm,Nat.pos_of_ne_zero hn,?_⟩
  rw [inv_pow, ← he, inv_pow, inv_inv]

include hr in
theorem prolongation_archimedean : MulArchimedean W.ValueGroup := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  constructor
  intro x y hy
  rcases le_or_gt x 1 with hx|hx
  · exact ⟨0, by simpa⟩
  obtain ⟨m,n,hm,_,he⟩ := common_powers R W hr π hπ hx
  obtain ⟨k,l,_,hl,hf⟩ := common_powers R W hr π hπ hy
  let t := (W.valuation (algebraMap F E π.val))⁻¹
  have ht : 1 ≤ t := by
    have h : W.valuation (algebraMap F E π.val) < 1 :=
      (strict_place R W hr _).mpr
        ((R.valuation_lt_one_iff π).mp hπ.not_isUnit)
    have hp : 0 < W.valuation (algebraMap F E π.val) :=
      W.valuation.pos_iff.mpr ((map_ne_zero (algebraMap F E)).mpr (show π.val ≠ 0 from fun h => hπ.ne_zero (Subtype.ext h)))
    exact ((one_lt_inv₀ hp).mpr h).le
  refine ⟨k*n,?_⟩
  calc
    x = x^1 := by rw [pow_one]
    _ ≤ x^m := pow_le_pow_right₀ hx.le hm
    _ = t^n := he
    _ ≤ (t^l)^n := pow_le_pow_left₀ zero_le
      (by simpa using (pow_le_pow_right₀ ht hl : t^1 ≤ t^l)) _
    _ = y^(k*n) := by rw [pow_mul, hf]

end TorusValue
#print axioms Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
#print axioms TorusValue.strict_place
#print axioms TorusValue.place_unit
#print axioms TorusValue.common_powers
#print axioms TorusValue.prolongation_archimedean
