/-
The unramified argument adapts the proof of ideleCharacterAt_eq_zpow by
the Langlands contributors (Copyright (c) 2026, Apache License 2.0).
Changes: use reciprocityHomEquiv with an arbitrary Hausdorff coefficient group;
work on the idele class quotient and take finite products in split coordinates.
See NOTICE.md for the pinned source and license.
-/
import Functoriality.ClassField.GaloisReciprocity
import Functoriality.Weil.Frobenius
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open TauCeti Functoriality Topology
open scoped PlaceCompletionExtension

namespace TorusGlobal
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    {v : Place k F}

/-- Put x at v, take 1 elsewhere, and pass to the actual idele class. -/
noncomputable def singleClass (v : Place k F) (x : v.Completionˣ) : IdeleClass k F :=
  QuotientGroup.mk (Idele.ofLocal v x)

/-- All geometric lifts and all local elements, with general coefficients.
In particular this applies to the nonarchimedean coefficient topology. -/
theorem unramified_value (c : WeilGroup k F →ₜ* A)
    (hu : ∀ w, IsInertiaElement v w → c w = 1) (Φ : GeometricFrobenius v)
    (x : v.Completionˣ) :
    reciprocityHomEquiv k F A c (singleClass v x) =
      c Φ.element ^ v.completionPlace.ord (x : v.Completion) := by
  obtain ⟨u, hu'⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.weilArtinMap v.Completion x)
  let n := v.completionPlace.ord (x : v.Completion)
  have hz : ClassFieldTheory.weilDegree v.Completion (u * Φ.localElement ^ n) = 1 := by
    rw [map_mul, map_zpow, weilDegree_of_mk_eq_weilArtinMap hu', Φ.weilDegree_localElement,
      ← ofAdd_zsmul, ← ofAdd_add]
    simp [n]
  have he := hu _ ⟨Φ.embedding, _, hz, isWeilRestriction_iff.2 rfl⟩
  rw [map_mul, map_zpow, isWeilRestriction_iff.mp Φ.isWeilRestriction,
    map_mul, map_zpow] at he
  rw [singleClass, reciprocityHomEquiv_apply, reciprocityEquiv_mk,
    reciprocityMap_ofLocal_of_mk_eq_weilArtinMap Φ.embedding hu',
    TopologicalAbelianization.lift_mk, map_inv]
  exact (inv_eq_iff_mul_eq_one.mpr (by simpa only [mul_comm] using he))

/-- Global triviality from triviality on each single-place component. -/
theorem class_kernel (c : WeilGroup k F →ₜ* A) (x : Idele k F)
    (h : ∀ v, reciprocityHomEquiv k F A c (singleClass v (Idele.toLocal v x)) = 1) :
    reciprocityHomEquiv k F A c (QuotientGroup.mk x) = 1 := by
  have hp := (hasProd_reciprocityMap x).map (TopologicalAbelianization.lift c)
    (map_continuous _)
  have h' : (fun v => TopologicalAbelianization.lift c
      (reciprocityMapAt v (Idele.toLocal v x))) = fun _ => (1 : A) := by
    funext v
    simpa only [singleClass, reciprocityHomEquiv_apply, reciprocityEquiv_mk,
      reciprocityMap_ofLocal] using h v
  rw [reciprocityHomEquiv_apply, reciprocityEquiv_mk]
  refine hp.unique ?_
  change HasProd (fun v => TopologicalAbelianization.lift c
    (reciprocityMapAt v (Idele.toLocal v x))) 1
  rw [h']
  exact hasProd_one

variable {I : Type*} [Fintype I]

/-- One character on the product of idele classes. -/
noncomputable def splitCharacter (c : I → (WeilGroup k F →ₜ* A)) :
    (I → IdeleClass k F) →ₜ* A where
  toFun x := ∏ i, reciprocityHomEquiv k F A (c i) (x i)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]
  continuous_toFun := by
    exact continuous_finsetProd _ fun i _ => (map_continuous _).comp (continuous_apply i)

/-- The split torus formula for any cocharacter, any uniformizer and every lift. -/
theorem split_uniformizer (c : I → (WeilGroup k F →ₜ* A))
    (hu : ∀ i w, IsInertiaElement v w → c i w = 1)
    (Φ : GeometricFrobenius v) (μ : I → ℤ)
    (t : v.Completionˣ) (ht : v.completionPlace.ord (t : v.Completion) = 1) :
    splitCharacter c (fun i => (singleClass v t) ^ μ i) =
      ∏ i, c i Φ.element ^ μ i := by
  change (∏ i, reciprocityHomEquiv k F A (c i) ((singleClass v t) ^ μ i)) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow, unramified_value (c i) (hu i) Φ, ht, zpow_one]

/-- Arbitrarily many good places at the same time, rank arbitrary (even zero). -/
theorem split_integral (c : I → (WeilGroup k F →ₜ* A))
    (x : I → Idele k F) (good : Set (Place k F))
    (hu : ∀ v ∈ good, ∀ i w, IsInertiaElement v w → c i w = 1)
    (hx : ∀ v ∈ good, ∀ i,
      v.completionPlace.ord (Idele.toLocal v (x i) : v.Completion) = 0)
    (hbad : ∀ v ∉ good, ∀ i, reciprocityHomEquiv k F A (c i)
      (singleClass v (Idele.toLocal v (x i))) = 1) :
    splitCharacter c (fun i => QuotientGroup.mk (x i)) = 1 := by
  change (∏ i, reciprocityHomEquiv k F A (c i) (QuotientGroup.mk (x i))) = 1
  apply Finset.prod_eq_one
  intro i _
  apply class_kernel
  intro v
  by_cases hv : v ∈ good
  · obtain ⟨Φ⟩ := nonempty_geometricFrobenius v
    rw [unramified_value (c i) (hu v hv i) Φ, hx v hv i, zpow_zero]
  · exact hbad v hv i

end TorusGlobal

#print axioms Functoriality.reciprocityEquiv
#print axioms Functoriality.reciprocityHomEquiv
#print axioms Functoriality.ideleCharacterAt_eq_zpow
#print axioms Functoriality.exists_geometricFrobenius_mk_eq_reciprocityMap
#print axioms Functoriality.galoisReciprocityEquiv
#print axioms TorusGlobal.unramified_value
#print axioms TorusGlobal.class_kernel
#print axioms TorusGlobal.splitCharacter
#print axioms TorusGlobal.split_uniformizer
#print axioms TorusGlobal.split_integral
