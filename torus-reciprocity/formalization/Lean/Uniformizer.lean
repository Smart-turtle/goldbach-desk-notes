import FrozenPoints
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
Every nonzero base point and invariant cocharacter give a unique single-place
point. A uniformizer of the original DVR still generates the open unit ball
in the closure used in the statement.
-/
noncomputable section
open Set
namespace TorusPoints
set_option maxHeartbeats 600000
variable {P F E M : Type} [Field F] [Field E] [Algebra F E]
  [AddCommGroup M] [Module ℤ M]
variable (L : IntermediateField F E) (a : (E ≃ₐ[F] E) →* (M ≃ₗ[ℤ] M))
  (W : P → ValuationSubring E)

theorem base_diagonal (v : P) (g : (W v).decompositionSubgroup F)
    {t : K W v} (ht : t ∈ base W F v) (ht₀ : t ≠ 0) (n : ℤ) :
    (t ^ n, t ^ n) ∈ closure (range fun y : L => (j W v y.val, j W v (g.val y.val))) := by
  have h := continuousAt_zpow₀ t n (Or.inl ht₀)
  refine (h.prodMk h).continuousWithinAt.mem_closure ht ?_
  rintro _ ⟨b, rfl⟩
  refine ⟨algebraMap F L (b ^ n), ?_⟩
  change (j W v (algebraMap F E (b^n)), j W v (g.val (algebraMap F E (b^n)))) =
    ((j W v (algebraMap F E b))^n, (j W v (algebraMap F E b))^n)
  rw [g.val.commutes, map_zpow₀ (algebraMap F E), map_zpow₀ (j W v)]

theorem single_exists_unique (v : P) (μ : M →+ ℤ)
    (hμ : ∀ (g : (W v).decompositionSubgroup F) (m : M), μ (a g.val m) = μ m)
    {t : K W v} (ht : t ∈ base W F v) (ht₀ : t ≠ 0) :
    ∃! x : adeles L a W, single W v μ t x.val := by
  classical
  let f : M → (K W v)ˣ := fun m => (Units.mk0 t ht₀) ^ (μ m)
  have hf : points L a W v f := by
    refine ⟨fun m n => by simp [f, zpow_add], ?_⟩
    intro g m
    simpa only [f, Units.val_zpow_eq_zpow_val, Units.val_mk0, hμ g m]
      using base_diagonal L W v g ht ht₀ (μ m)
  let x : X W M := Function.update 1 v f
  have hv : x v = f := Function.update_self _ _ _
  have ho (w : P) (h : w ≠ v) : x w = 1 := Function.update_of_ne h _ _
  have hx : x ∈ adeles L a W := by
    refine ⟨?_, (Set.finite_singleton v).subset ?_⟩
    · intro w
      by_cases h : w = v
      · subst w; rw [hv]; exact hf
      · rw [ho w h]; exact points_one L a W w
    · intro w hw
      by_contra hn
      apply hw
      rw [ho w hn]
      simp [integral]
  have hs : single W v μ t x :=
    ⟨ho, fun m => by simp [hv, f]⟩
  refine ⟨⟨x,hx⟩, hs, ?_⟩
  intro y hy
  apply Subtype.ext
  change y.val = x
  funext w
  by_cases hw : w = v
  · subst w
    funext m
    exact Units.ext ((hy.2 m).trans (hs.2 m).symm)
  · rw [hy.1 w hw, ho w hw]

def uniform (F : Type) [Field F] [Algebra F E] (v : P) (t : K W v) : Prop :=
  t ∈ base W F v ∧ t ≠ 0 ∧
  ∀ y ∈ base W F v, Valued.v (R := K W v) y < 1 ↔
    ∃ b ∈ base W F v, Valued.v (R := K W v) b ≤ 1 ∧ y = t * b

abbrev placeMap (F : Type) [Field F] [Algebra F E] (v : P) : F →+* K W v :=
  (j W v).comp (algebraMap F E)

theorem placeMap_val (v : P) (x : F) :
    Valued.v (placeMap W F v x) = (W v).valuation (algebraMap F E x) := by
  exact Valued.valuedCompletion_apply (WithVal.toVal (W v).valuation (algebraMap F E x))

theorem placeMap_strict (v : P) (R : ValuationSubring F)
    (hR : (W v).comap (algebraMap F E) = R) (x : F) :
    Valued.v (placeMap W F v x) < 1 ↔ R.valuation x < 1 := by
  rw [placeMap_val, ← ValuationSubring.mem_nonunits_iff,
    ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← hR, ValuationSubring.mem_comap,
    map_inv₀, map_eq_zero]

theorem base_valuation (v : P) {y : K W v} (hy : y ∈ base W F v) :
    ∃ x : F, Valued.v y = Valued.v (placeMap W F v x) := by
  by_cases h0 : y = 0
  · exact ⟨0, by rw [map_zero, h0]⟩
  let w := Valued.v (R := K W v)
  have h : IsOpen {b : K W v | w.restrict b = w.restrict y} :=
    Valued.isOpen_sphere _ (by simpa only [ne_eq, Valuation.restrict_eq_zero_iff, map_eq_zero] using h0)
  obtain ⟨z, hz, x, rfl⟩ := mem_closure_iff.mp hy _ h (show y ∈ {b | w.restrict b = w.restrict y} from rfl)
  refine ⟨x, ?_⟩
  change w.restrict (placeMap W F v x) = w.restrict y at hz
  exact le_antisymm (w.restrict_le_iff.mp hz.ge) (w.restrict_le_iff.mp hz.le)

theorem uniform_from_dvr (v : P) (R : ValuationSubring F) [IsDiscreteValuationRing R]
    (hR : (W v).comap (algebraMap F E) = R) (π : R) (hp : Irreducible π) :
    uniform W F v (placeMap W F v π.val) := by
  let φ := placeMap W F v
  have hz : (π : F) ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  have hz' : φ π.val ≠ 0 := (map_ne_zero φ).mpr hz
  have hv : Valued.v (φ π.val) < 1 := by
    apply (placeMap_strict W v R hR _).mpr
    rw [← R.valuation_lt_one_iff]
    exact hp.not_isUnit
  refine ⟨subset_closure ⟨π.val, rfl⟩, hz', ?_⟩
  intro y hy
  constructor
  · intro hy'
    obtain ⟨x,hx⟩ := base_valuation W v hy
    have hlt : R.valuation x < 1 :=
      (placeMap_strict W v R hR x).mp (hx ▸ hy')
    let z : R := ⟨x,(R.valuation_le_one_iff _).mp hlt.le⟩
    have hm := (R.valuation_lt_one_iff z).mpr hlt
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer π |>.mp hp,
      Ideal.mem_span_singleton] at hm
    obtain ⟨b,hb⟩ := hm
    have he : x = (π:F) * (b:F) := congrArg Subtype.val hb
    refine ⟨y / φ π.val, ?_, ?_, (mul_div_cancel₀ _ hz').symm⟩
    · refine (continuous_id.div_const (φ π.val)).continuousAt.continuousWithinAt.mem_closure hy ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨a / π.val, map_div₀ φ a π.val⟩
    · have hb' : Valued.v (φ b.val) ≤ 1 := by
        rw [show φ = placeMap W F v from rfl, placeMap_val, ValuationSubring.valuation_le_one_iff,
          ← ValuationSubring.mem_comap, hR]
        exact b.prop
      rw [map_div₀, div_le_one₀ ((Valued.v (R := K W v)).pos_iff.mpr hz'), hx, he, map_mul, map_mul]
      exact mul_le_of_le_one_right zero_le hb'
  · rintro ⟨b, _, hb, rfl⟩
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hb) hv

theorem exists_uniform (v : P) (R : ValuationSubring F) [IsDiscreteValuationRing R]
    (hR : (W v).comap (algebraMap F E) = R) :
    ∃ t : K W v, uniform W F v t := by
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact ⟨_, uniform_from_dvr W v R hR π hp⟩

end TorusPoints
#print axioms TorusPoints.base_diagonal
#print axioms TorusPoints.single_exists_unique
#print axioms TorusPoints.placeMap_val
#print axioms TorusPoints.placeMap_strict
#print axioms TorusPoints.base_valuation
#print axioms TorusPoints.uniform_from_dvr
#print axioms TorusPoints.exists_uniform
