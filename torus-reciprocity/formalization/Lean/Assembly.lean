import Adelic
import FrozenFrob
import Mathlib.Basic.Complex.Basic

/-!
A sufficient input for the conclusion with the actual graph and subgroup
definitions. The input is one continuous, k-valued character on the restricted
product, trivial on rational points. At each good place it suffices to supply
a value rule for ONE geometric lift and ONE irreducible of the original DVR,
tested on points whose coordinate valuations match the given cocharacter.
This is the arithmetic input that remains to be constructed.
-/
noncomputable section
open RestrictedProduct TorusFrob
namespace TorusPoints
set_option maxHeartbeats 800000

variable {P F E M : Type} [Field F] [Field E] [Algebra F E]
  [AddCommGroup M] [Module ℤ M]
variable (L : IntermediateField F E) (a : (E ≃ₐ[F] E) →* (M ≃ₗ[ℤ] M))
  (W : P → ValuationSubring E)

theorem uniform_val_lt {v : P} {t : K W v} (ht : uniform W F v t) :
    Valued.v t < 1 := by
  have h1 : (1 : K W v) ∈ base W F v :=
    subset_closure ⟨1, (placeMap W F v).map_one⟩
  exact (ht.2.2 _ ht.1).mpr ⟨1,h1,(map_one _).le,(mul_one t).symm⟩

theorem uniform_val_eq {v : P} {t s : K W v} (ht : uniform W F v t)
    (hs : uniform W F v s) : Valued.v t = Valued.v s := by
  have hle {x y : K W v} (hx : uniform W F v x) (hy : uniform W F v y) :
      Valued.v x ≤ Valued.v y := by
    obtain ⟨b,_,hb,h⟩ := (hy.2.2 _ hx.1).mp (uniform_val_lt W hx)
    rw [h,map_mul]
    exact mul_le_of_le_one_right zero_le hb
  exact le_antisymm (hle ht hs) (hle hs ht)

variable [DecidableEq P] {k : Type} [NormedField k]
  (R : P → ValuationSubring F) (U : Set P)
  (c : (E ≃ₐ[F] E) → (M →+ ℤ) → kˣ) (ψ : RP L a W →* kˣ)

def localInput : Prop :=
  ∀ v ∈ U, ∃ (γ : (W v).decompositionSubgroup F) (π : R v),
    frob (R v) (W v) γ ∧ Irreducible π ∧
    ∀ μ : M →+ ℤ, (∀ (δ : (W v).decompositionSubgroup F) m, μ (a δ.val m) = μ m) →
    ∀ z : localGroup L a W v,
      (∀ m, Valued.v (z.val m).val = Valued.v (placeMap W F v π.val) ^ μ m) →
      ψ (mulSingle (localUnits L a W) v z) = c γ.val μ

theorem good_integral (hl : localInput L a W R U c ψ)
    (v : P) (hv : v ∈ U) (z : localGroup L a W v) (hz : z ∈ localUnits L a W v) :
    ψ (mulSingle (localUnits L a W) v z) = 1 := by
  obtain ⟨γ,π,_,_,h⟩ := hl v hv
  have h0 := h 0 (fun _ _ => rfl)
  have e := h0 1 (fun m => by simp)
  rw [mulSingle_one,map_one] at e
  refine (h0 z ?_).trans e.symm
  intro m
  rw [AddMonoidHom.zero_apply, zpow_zero]
  exact hz m

variable {p l : ℕ} [Fact p.Prime] [CharP F p] [Fact l.Prime] [NormedAlgebra ℚ_[l] k]
  [Algebra.IsAlgebraic F E] [∀ v, IsDiscreteValuationRing (R v)]
  (hR : ∀ v, (W v).comap (algebraMap F E) = R v)
  (hu : ∀ v ∈ U, ∀ γ ∈ (W v).inertiaSubgroup F,
    a γ.val = 1 ∧ ∀ μ, c γ.val μ = 1)
  (hc : ∀ g ∈ weil p, ∀ h ∈ weil p, ∀ μ,
    c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom))

omit [Algebra.IsAlgebraic F E] in
include hR hu hc in
theorem all_single_values (hl : localInput L a W R U c ψ)
    (v : P) (hv : v ∈ U) (γ : (W v).decompositionSubgroup F) (hg : frob (R v) (W v) γ)
    (μ : M →+ ℤ) (hμ : ∀ (δ : (W v).decompositionSubgroup F) m, μ (a δ.val m) = μ m)
    (t : K W v) (ht : uniform W F v t) (x : adeles L a W) (hx : single W v μ t x.val) :
    ψ (adelicEquiv L a W x) = c γ.val μ := by
  obtain ⟨δ,π,hd,hπ,h⟩ := hl v hv
  have he := uniform_val_eq W ht (uniform_from_dvr W v (R v) (hR v) π hπ)
  conv_lhs => rw [adelicEquiv_single L a W x v hx.1]
  refine (h μ hμ _ ?_).trans (frob_independent (R v) (W v) a c (hu v hv) hc δ γ hd hg μ)
  intro m
  rw [adelicEquiv_apply, hx.2, map_zpow₀, he]

include hR hu hc in
/-- Assembly, conditional only on the indicated input character and the
hypotheses carried over from the question. No topology on the target complex
numbers or continuity of the field isomorphism is used. -/
theorem assemble (ι : k ≃+* ℂ) (hne : p ≠ l)
    (hψ : Continuous ψ) (hp : ∀ x : adeles L a W,
      rational L a W x.val → ψ (adelicEquiv L a W x) = 1)
    (hl : localInput L a W R U c ψ) :
    ∃ A : Subgroup (X W M), (∀ x, x ∈ A ↔ (∀ v, points L a W v (x v)) ∧
      {v | ¬integral W v (x v)}.Finite) ∧
    ∃ H : Subgroup A, (∀ x : A, x ∈ H ↔ rational L a W x.val) ∧
    ∃ χ : (A ⧸ H) →* ℂˣ,
      let f := fun x : A => χ (QuotientGroup.mk' H x)
      (∃ N : ∀ v, Set (K W v), (∀ v, IsOpen (N v) ∧ 1 ∈ N v) ∧
        ∀ x : A, (∀ v ∈ U, integral W v (x.val v)) →
          (∀ v ∉ U, ∀ m, (x.val v m).val ∈ N v) → f x = 1) ∧
      ∀ v ∈ U, (∃ γ : (W v).decompositionSubgroup F,
          frob (R v) (W v) γ ∧ γ.val ∈ weil p) ∧ (∃ t, uniform W F v t) ∧
        ∀ γ : (W v).decompositionSubgroup F, frob (R v) (W v) γ → γ.val ∈ weil p ∧
        ∀ μ : M →+ ℤ, (∀ (δ : (W v).decompositionSubgroup F) m, μ (a δ.val m) = μ m) →
        ∀ t, uniform W F v t →
          (∃ x : A, single W v μ t x.val) ∧
          ∀ x : A, single W v μ t x.val → (f x).val = ι (c γ.val μ).val := by
  let g := ψ.comp (adelicEquiv L a W).toMonoidHom
  have hg : rationals L a W ≤ g.ker := fun x hx => hp x hx
  let ιu := Units.map ι.toMonoidHom
  refine ⟨adeles L a W, mem_adeles L a W, rationals L a W, mem_rationals L a W,
    ιu.comp (QuotientGroup.lift _ g hg), ?_⟩
  constructor
  · obtain ⟨N,hopen,hN⟩ := adelic_box L a W hne R hR U ψ hψ (good_integral L a W R U c ψ hl)
    refine ⟨N,hopen,?_⟩
    intro x hx hy
    change ιu (ψ (adelicEquiv L a W x)) = 1
    rw [hN x hx hy,map_one]
  · intro v hv
    obtain ⟨γ,_,hγ,_,_⟩ := hl v hv
    refine ⟨⟨γ,hγ,frob_in_weil (R v) (W v) γ hγ⟩, exists_uniform W v (R v) (hR v), ?_⟩
    intro δ hδ
    refine ⟨frob_in_weil (R v) (W v) δ hδ, ?_⟩
    intro μ hμ t ht
    refine ⟨(single_exists_unique L a W v μ hμ ht.1 ht.2.1).exists, ?_⟩
    intro x hx
    change ι (ψ (adelicEquiv L a W x)).val = _
    rw [all_single_values L a W R U c ψ hR hu hc hl v hv δ hδ μ hμ t ht x hx]

end TorusPoints
#print axioms TorusPoints.uniform_val_lt
#print axioms TorusPoints.uniform_val_eq
#print axioms TorusPoints.good_integral
#print axioms TorusPoints.all_single_values
#print axioms TorusPoints.assemble
