import FrozenReduction
import AllLifts

/-!
The arithmetic task may be tested at the specific geometric lift and DVR
uniformizer chosen below. Neither existence statement is a hypothesis.
The valuation rule and the global continuous character remain to be proved.
-/
namespace TorusPoints
open RestrictedProduct
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

theorem dvr_irreducible {F : Type} [Field F]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) :
    ∃ π : v.val, Irreducible π := by
  let _ : IsDiscreteValuationRing v.val := v.property
  exact IsDiscreteValuationRing.exists_irreducible v.val

def FixedValueStep : Prop := by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let M := Fin n → ℤ
    let Y := M →+ ℤ
    let consts := fun x : E => ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x
    let geom := {g : G | ∀ x : E, consts x → g x = x}
    let weil := {g : G | ∃ r : ℕ,
      (∀ x : E, consts x → g x = x ^ (p ^ r)) ∨
      (∀ x : E, consts x → (g⁻¹) x = x ^ (p ^ r))}
    ∀ (L : IntermediateField F E) [FiniteDimensional F L] [IsGalois F L]
      (a : G →* (M ≃ₗ[ℤ] M)) (c : G → Y → kˣ) (B : Subalgebra (Padic l) k)
      (W : P → ValuationSubring E),
    let D := fun v : P => (W v).decompositionSubgroup F
    let U := {v : P | ∀ γ ∈ (W v).inertiaSubgroup F,
      a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}
    p ≠ l →
    (∀ g : G, (∀ y : L, g y.val = y.val) → a g = 1) →
    ∀ hW : (∀ v, (W v).comap (algebraMap F E) = v.val),
    FiniteDimensional (Padic l) B →
    (∀ g ∈ weil, ∀ μ : Y, (c g μ).val ∈ B) →
    (∀ μ : Y, ContinuousOn (fun g => (c g μ).val) geom) →
    (∀ g ∈ weil, ∀ μ ν : Y, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ weil, ∀ h ∈ weil, ∀ μ : Y,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite →
    ∃ ψ : RP L a W →* kˣ, Continuous ψ ∧
      (∀ x : adeles L a W, rational L a W x.val → ψ (adelicEquiv L a W x) = 1) ∧
      ∀ v ∈ U,
        let γ := (TorusNyll.at_every_place p W hW v).choose
        let π := (dvr_irreducible v).choose
        ∀ μ : Y, (∀ (δ : D v) m, μ (a δ.val m) = μ m) →
        ∀ z : localGroup L a W v,
          (∀ m, Valued.v (z.val m).val = Valued.v (placeMap W F v π.val) ^ μ m) →
          ψ (mulSingle (localUnits L a W) v z) = c γ.val μ

theorem arithmetic_of_fixed (H : FixedValueStep) : ArithmeticStep := by
  classical
  intro p l n hp hl F k _ _ _ _ _ _ _ ι P E G M Y consts geom weil L _ _ a c B W
    D U hne ha hW hB hcB hcont hadd hmul hfin
  obtain ⟨ψ,hψ,hpψ,h⟩ :=
    H p l n F k ι L a c B W hne ha hW hB hcB hcont hadd hmul hfin
  refine ⟨ψ,hψ,hpψ,?_⟩
  intro v hv
  have ex := TorusNyll.at_every_place p W hW v
  exact ⟨ex.choose, (dvr_irreducible v).choose, ex.choose_spec.1,
    (dvr_irreducible v).choose_spec, h v hv⟩

theorem fixed_reduction (H : FixedValueStep) : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let M := Fin n → ℤ
    let Y := M →+ ℤ
    let consts := fun x : E => ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x
    let geom := {g : G | ∀ x : E, consts x → g x = x}
    let weil := {g : G | ∃ r : ℕ,
      (∀ x : E, consts x → g x = x ^ (p ^ r)) ∨
      (∀ x : E, consts x → (g⁻¹) x = x ^ (p ^ r))}
    ∀ (L : IntermediateField F E) [FiniteDimensional F L] [IsGalois F L]
      (a : G →* (M ≃ₗ[ℤ] M)) (c : G → Y → kˣ) (B : Subalgebra (Padic l) k)
      (W : P → ValuationSubring E),
    let D := fun v : P => (W v).decompositionSubgroup F
    let U := {v : P | ∀ γ ∈ (W v).inertiaSubgroup F,
      a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let frob := fun (v : P) (γ : D v) =>
      ∀ x : W v, (W v).valuation ((γ⁻¹).val x.val - x.val ^ (q v)) < 1
    let K := fun v : P => (W v).valuation.Completion
    let j := fun (v : P) (y : E) => (↑(WithVal.toVal (W v).valuation y) : K v)
    let base := fun v : P => closure (Set.range fun t : F => j v (algebraMap F E t))
    let uniform := fun (v : P) (t : K v) => t ∈ base v ∧ t ≠ 0 ∧
      (∀ y ∈ base v, Valued.v (R := K v) y < 1 ↔
        ∃ b ∈ base v, Valued.v (R := K v) b ≤ 1 ∧ y = t * b)
    let X := (v : P) → M → (K v)ˣ
    let integral := fun (v : P) (x : M → (K v)ˣ) =>
      ∀ m : M, Valued.v (R := K v) (x m).val = 1
    let points := fun (v : P) (x : M → (K v)ˣ) =>
      (∀ m m' : M, x (m + m') = x m * x m') ∧
      ∀ (γ : D v) (m : M), ((x m).val, (x (a γ.val m)).val) ∈
        closure (Set.range fun y : L => (j v y.val, j v (γ.val y.val)))
    let rational := fun x : X => ∃ b : M → Lˣ,
      (∀ m m' : M, b (m + m') = b m * b m') ∧
      (∀ (g : G) (m : M), g (b m).val.val = (b (a g m)).val.val) ∧
      ∀ v m, (x v m).val = j v (b m).val.val
    let single := fun (v : P) (μ : Y) (t : K v) (x : X) =>
      (∀ w, w ≠ v → x w = 1) ∧
      ∀ m, (x v m).val = t ^ (μ m)
    p ≠ l →
    (∀ g : G, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, (W v).comap (algebraMap F E) = v.val) →
    FiniteDimensional (Padic l) B →
    (∀ g ∈ weil, ∀ μ : Y, (c g μ).val ∈ B) →
    (∀ μ : Y, ContinuousOn (fun g => (c g μ).val) geom) →
    (∀ g ∈ weil, ∀ μ ν : Y, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ weil, ∀ h ∈ weil, ∀ μ : Y,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite →
    ∃ A : Subgroup X, (∀ x : X, x ∈ A ↔
      (∀ v, points v (x v)) ∧ Set.Finite {v : P | ¬ integral v (x v)}) ∧
    ∃ H : Subgroup A, (∀ x : A, x ∈ H ↔ rational x.val) ∧
    ∃ χ : (A ⧸ H) →* ℂˣ,
      let f := fun x : A => χ (QuotientGroup.mk' H x)
      (∃ N : ∀ v, Set (K v), (∀ v, IsOpen (N v) ∧ 1 ∈ N v) ∧
        ∀ x : A, (∀ v ∈ U, integral v (x.val v)) →
          (∀ v ∉ U, ∀ m, (x.val v m).val ∈ N v) → f x = 1) ∧
      ∀ v ∈ U, (∃ γ : D v, frob v γ ∧ γ.val ∈ weil) ∧ (∃ t, uniform v t) ∧
        ∀ γ : D v, frob v γ → γ.val ∈ weil ∧
        ∀ μ : Y, (∀ (δ : D v) (m : M), μ (a δ.val m) = μ m) →
        ∀ t, uniform v t →
          (∃ x : A, single v μ t x.val) ∧
          ∀ x : A, single v μ t x.val → (f x).val = ι (c γ.val μ).val) := frozen_reduction (arithmetic_of_fixed H)

end TorusPoints
#print axioms TorusPoints.dvr_irreducible
#print axioms TorusPoints.arithmetic_of_fixed
#print axioms TorusPoints.fixed_reduction
