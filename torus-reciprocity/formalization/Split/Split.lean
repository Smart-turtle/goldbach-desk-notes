import Geometric
import SplitParameter
import LocalKernel

/-!
Split-torus reciprocity in Deicyde's function-field model. The arithmetic
coefficient field stays nonarchimedean until the last algebraic change of
coefficients. The local rule covers every valuation fibre.
-/
open TauCeti Functoriality Topology
open scoped PlaceCompletionExtension
namespace TorusGlobal
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP F p]
  {B : Type} [NormedField B] [NormedAlgebra ℚ_[l] B] {I : Type} [Fintype I]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200

/-- One character, simultaneously trivial on the required box of local
points and prescribed on each valuation fibre at every unramified place. -/
theorem split_reciprocity (hne : p ≠ l) (c : WeilGroup k F → (I → ℤ) → Bˣ)
    (hm : MultiplicativeLaw c) (ha : AdditiveLaw c) (ht : OnGeometric c)
    (U : Set (Place k F)) (hu : ∀ v ∈ U, ∀ w, IsInertiaElement v w → ∀ y, c w y = 1) :
    ∃ ψ : (I → IdeleClass k F) →ₜ* Bˣ,
      (∃ N : (v : Place k F) → Set v.Completion,
        (∀ v, IsOpen (N v) ∧ (1 : v.Completion) ∈ N v) ∧
        ∀ x : I → Idele k F,
          (∀ v ∈ U, ∀ i, v.completionPlace.ord (Idele.toLocal v (x i) : v.Completion) = 0) →
          (∀ v ∉ U, ∀ i, (Idele.toLocal v (x i)).val ∈ N v) →
          ψ (fun i => QuotientGroup.mk (x i)) = 1) ∧
      ∀ v ∈ U, ∀ (Φ : GeometricFrobenius v) (y : I → ℤ) (x : I → v.Completionˣ),
        (∀ i, v.completionPlace.ord (x i : v.Completion) = y i) →
        ψ (fun i => singleClass v (x i)) = c Φ.element y := by
  classical
  let d := components c hm ht
  have hd (v) (hv : v ∈ U) (i : I) (w) (hw : IsInertiaElement v w) : d i w = 1 :=
    hu v hv w hw (Pi.single i 1)
  refine ⟨splitCharacter d,?_,?_⟩
  · choose N hN h1 h using fun v : Place k F => common_local_kernel hne v d
    refine ⟨N,fun v => ⟨hN v,h1 v⟩,?_⟩
    intro x hx hx'
    exact split_integral d x U hd hx (fun v hv i => h v i _ (hx' v hv i))
  · intro v hv Φ y x hx
    change (∏ i, reciprocityHomEquiv k F Bˣ (d i) (singleClass v (x i))) = _
    rw [← components_prod c hm ht ha Φ.element y]
    exact Finset.prod_congr rfl fun i _ => by rw [unramified_value (d i) (hd v hv i) Φ, hx]

/-- The abstract change of coefficients requires no topological hypothesis.
The same character is used for the box and for all the Frobenius values. -/
theorem split_abstract {A : Type} [Field A] (ι : B ≃+* A) (hne : p ≠ l)
    (c : WeilGroup k F → (I → ℤ) → Bˣ)
    (hm : MultiplicativeLaw c) (ha : AdditiveLaw c) (ht : OnGeometric c)
    (U : Set (Place k F)) (hu : ∀ v ∈ U, ∀ w, IsInertiaElement v w → ∀ y, c w y = 1) :
    ∃ χ : (I → IdeleClass k F) →* Aˣ,
      (∃ N : (v : Place k F) → Set v.Completion,
        (∀ v, IsOpen (N v) ∧ (1 : v.Completion) ∈ N v) ∧
        ∀ x : I → Idele k F,
          (∀ v ∈ U, ∀ i, v.completionPlace.ord (Idele.toLocal v (x i) : v.Completion) = 0) →
          (∀ v ∉ U, ∀ i, (Idele.toLocal v (x i)).val ∈ N v) →
          χ (fun i => QuotientGroup.mk (x i)) = 1) ∧
      ∀ v ∈ U, ∀ (Φ : GeometricFrobenius v) (y : I → ℤ) (x : I → v.Completionˣ),
        (∀ i, v.completionPlace.ord (x i : v.Completion) = y i) →
        (χ (fun i => singleClass v (x i))).val = ι (c Φ.element y).val := by
  obtain ⟨ψ,⟨N,hN,h⟩,hv⟩ := split_reciprocity hne c hm ha ht U hu
  refine ⟨(Units.map ι.toMonoidHom).comp ψ.toMonoidHom,⟨N,hN,?_⟩,?_⟩
  · intro x hx hb
    change Units.map ι.toMonoidHom (ψ _) = _
    rw [h x hx hb, map_one]
  · intro v hg Φ y x hx
    change ι (ψ _).val = _
    rw [hv v hg Φ y x hx]

end TorusGlobal
#print axioms TorusGlobal.split_reciprocity
#print axioms TorusGlobal.split_abstract
