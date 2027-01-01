import Functoriality.ClassField.ReciprocityMap
import ValuedBox

/-!
Choose a single neighbourhood for all coordinates at a given bad place.
The coefficient field carries its own nonarchimedean topology throughout.
-/
open TauCeti Functoriality Topology
open scoped PlaceCompletionExtension

namespace TorusGlobal
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP F p]
  {B : Type} [NormedField B] [NormedAlgebra ℚ_[l] B]

theorem local_kernel (hne : p ≠ l) (v : Place k F) (c : WeilGroup k F →ₜ* Bˣ) :
    ∃ N : Set v.Completion, IsOpen N ∧ (1 : v.Completion) ∈ N ∧
      ∀ x : v.Completionˣ, x.val ∈ N →
        reciprocityHomEquiv k F Bˣ c (QuotientGroup.mk (Idele.ofLocal v x)) = 1 := by
  have : CharP v.Completion p := charP_of_injective_algebraMap (algebraMap F v.Completion).injective p
  let ρ := (TopologicalAbelianization.lift c).comp (reciprocityMapAt v)
  let a := fun _ : Unit => Units.coeHom v.Completion
  have he : IsInducing (fun x : v.Completionˣ => fun i => a i x) :=
    IsInducing.of_comp (continuous_pi fun _ => Units.continuous_val)
      (continuous_apply ()) (Units.isEmbedding_val₀ (G₀ := v.Completion)).isInducing
  obtain ⟨N,hN,h1,h⟩ := TorusReuse.valued_box hne a he
    ((Units.coeHom B).comp ρ.toMonoidHom) (Units.continuous_val.comp ρ.continuous)
  refine ⟨N,hN,h1,?_⟩
  intro x hx
  rw [reciprocityHomEquiv_apply, reciprocityEquiv_mk, reciprocityMap_ofLocal]
  exact Units.ext (h x (fun _ => hx))

theorem common_local_kernel {I : Type*} [Finite I] (hne : p ≠ l)
    (v : Place k F) (c : I → (WeilGroup k F →ₜ* Bˣ)) :
    ∃ N : Set v.Completion, IsOpen N ∧ (1 : v.Completion) ∈ N ∧
      ∀ i, ∀ x : v.Completionˣ, x.val ∈ N →
        reciprocityHomEquiv k F Bˣ (c i) (QuotientGroup.mk (Idele.ofLocal v x)) = 1 := by
  choose n hn h1 hm using fun i => local_kernel hne v (c i)
  refine ⟨⋂ i, n i,isOpen_iInter_of_finite hn,Set.mem_iInter.mpr h1,?_⟩
  intro i x hx
  exact hm i x (Set.mem_iInter.mp hx i)

end TorusGlobal
#print axioms TorusGlobal.local_kernel
#print axioms TorusGlobal.common_local_kernel
