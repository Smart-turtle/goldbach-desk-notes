import Functoriality.Weil.Global
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.Normed.Field.Basic

/-!
When the lattice action is trivial, the original crossed law makes each
evaluation a homomorphism. Continuity of its field value on the degree-zero
subgroup suffices. We use neither a continuous field embedding into the
complex numbers nor any choice of roots.
-/
open TauCeti Functoriality Topology
namespace TorusGlobal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
    {B : Type} [NormedField B] {I : Type} [Fintype I]
    (c : WeilGroup k F → (I → ℤ) → Bˣ)

def OnGeometric : Prop := ∀ y, ContinuousOn (fun w => (c w y).val)
  {w | WeilGroup.degree k F w = 1}

def MultiplicativeLaw : Prop := ∀ u v y, c (u*v) y = c u y * c v y

def AdditiveLaw : Prop := ∀ u y z, c u (y+z) = c u y * c u z

variable (hm : MultiplicativeLaw c) (ht : OnGeometric c)

noncomputable def evaluation (hm : MultiplicativeLaw c) (ht : OnGeometric c) (y : I → ℤ) :
    WeilGroup k F →ₜ* Bˣ := by
  let φ : WeilGroup k F →* Bˣ :=
    { toFun := fun w => c w y
      map_one' := by
        have he := hm 1 1 y
        rw [one_mul] at he
        exact mul_right_cancel (he.symm.trans (one_mul _).symm)
      map_mul' := fun u v => hm u v y }
  refine ⟨φ, continuous_of_continuousAt_one φ ?_⟩
  have ho : IsOpen {w | WeilGroup.degree k F w = 1} :=
    (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage (WeilGroup.continuous_degree k F)
  have h1 : (1 : WeilGroup k F) ∈ {w | WeilGroup.degree k F w = 1} :=
    map_one (WeilGroup.degree k F)
  exact (Units.isEmbedding_val₀ (G₀ := B)).isInducing.continuousAt_iff.mpr
    ((ht y).continuousAt (ho.mem_nhds h1))

variable [DecidableEq I]

noncomputable def components (hm : MultiplicativeLaw c) (ht : OnGeometric c) (i : I) :
    WeilGroup k F →ₜ* Bˣ := evaluation c hm ht (Pi.single i 1)

omit [Fintype I] in
include hm ht in
theorem components_apply (i : I) (w : WeilGroup k F) :
    components c hm ht i w = c w (Pi.single i 1) := rfl

include hm ht in
theorem components_prod (ha : AdditiveLaw c) (w : WeilGroup k F) (y : I → ℤ) :
    ∏ i : I, (components c hm ht i w) ^ (y i) = c w y := by
  let f : (I → ℤ) →+ Additive Bˣ :=
    AddMonoidHom.mk' (fun y => Additive.ofMul (c w y)) (fun y z => by
      rw [ha w y z]
      rfl)
  have he : (∑ i : I, (y i) • (Pi.single i 1 : I → ℤ)) = y := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  apply Additive.ofMul.injective
  rw [ofMul_prod]
  change _ = f y
  conv_rhs => rw [← he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, ofMul_zpow]; rfl

end TorusGlobal
#print axioms TorusGlobal.evaluation
#print axioms TorusGlobal.components_apply
#print axioms TorusGlobal.components_prod
