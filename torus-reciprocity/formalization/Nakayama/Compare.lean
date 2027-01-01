import ChangeSection
import ClassTransfer

/-!
Local to global comparison of transfers. A compatible map of extensions and
lifts of the coset representatives are sufficient. The given global section
is arbitrary. No unproved compatibility of the two transfer maps is assumed.
-/
open CategoryTheory MonoidalCategory groupCohomology TensorProduct
open scoped TensorProduct
namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite

variable {G E D H : Type} [Group G] [Group E] [Group D] [Group H]
  {C : Rep.{0} ℤ G} {q : cocycles₂ C} {A : Rep.{0} ℤ D} {d : cocycles₂ A}
  (P : Presentation C q E) (Q : Presentation A d H)
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

/-- The index equivalence records one representative of each left coset. -/
structure Comparison (R : Type) where
  f : H →* E
  j : D →* G
  embed : A.V →ₗ[ℤ] C.V
  proj : ∀ u, P.proj (f u) = j (Q.proj u)
  ker : ∀ a, f (Q.i a) = P.i (embed a)
  lift : R → E
  ix : R × D ≃ G
  index : ∀ r t, ix (r,t) = P.proj (lift r) * j t

theorem conjugate_kernel (h : Exact P) (u : E) (a : C.V) :
    u * P.i a * u⁻¹ = P.i (C.ρ (P.proj u) a) := by
  have ha (x y : C.V) : P.i x * P.i y = P.i y * P.i x := by
    rw [← P.kernel_mul, add_comm, P.kernel_mul]
  have e : u * P.i a = P.i (C.ρ (P.proj u) a) * u := by
    calc
      _ = (P.i (first P h u) * P.s (P.proj u)) * P.i a := by rw [decompose]
      _ = _ := by rw [mul_assoc, P.conjugation, ← mul_assoc, ha, mul_assoc, decompose]
  rw [e, mul_inv_cancel_right]

variable {P Q} {R : Type} (J : Comparison P Q R)

def comparisonSection (g : G) : E :=
  J.lift (J.ix.symm g).1 * J.f (Q.s (J.ix.symm g).2)

theorem comparison_isSection (g : G) : P.proj (comparisonSection J g) = g := by
  rw [comparisonSection, map_mul, J.proj, Q.proj_section, ← J.index,
    Prod.mk.eta, J.ix.apply_symm_apply]

def conjugatedMap (r : R) : A.V →ₗ[ℤ] C.V :=
  (C.ρ (P.proj (J.lift r))).comp J.embed

def comparisonTerm (k : Exact Q) (g : G) (u : H) : C.V :=
  conjugatedMap J (J.ix.symm g).1 (schreier Q k (J.ix.symm g).2 u)

theorem comparison_term_eq (h : Exact P) (k : Exact Q) (g : G) (u : H) :
    P.i (comparisonTerm J k g u) =
      comparisonSection J g * J.f u * (comparisonSection J (g * P.proj (J.f u)))⁻¹ := by
  obtain ⟨⟨r,t⟩,rfl⟩ := J.ix.surjective g
  have e : J.ix (r,t) * P.proj (J.f u) = J.ix (r, t * Q.proj u) := by
    rw [J.index, J.index, J.proj, map_mul, mul_assoc]
  rw [e]
  simp only [comparisonTerm, comparisonSection, Equiv.symm_apply_apply,
    conjugatedMap, LinearMap.comp_apply, ← conjugate_kernel P h, ← J.ker,
    schreier_eq, map_mul, map_inv, mul_inv_rev, mul_assoc]

variable [Finite G] [Finite D] [Finite R] (Y : Rep.{0} ℤ G)

/-- Local tensor mapped to the sum of its conjugates in the global tensor. -/
def inductionMap : (A ⊗ Rep.res J.j Y).V →+ (C ⊗ Y).V :=
  AddMonoidHom.mk' (fun z =>
    ∑ r : R, TensorProduct.map (conjugatedMap J r) (Y.ρ (P.proj (J.lift r))) z)
    (fun _ _ => by simp only [map_add, Finset.sum_add_distrib])

omit [Finite G] [Finite D] in
theorem inductionMap_apply (z : (A ⊗ Rep.res J.j Y).V) :
    inductionMap J Y z =
      ∑ r : R, TensorProduct.map (conjugatedMap J r) (Y.ρ (P.proj (J.lift r))) z := rfl

theorem comparison_term_sum (k : Exact Q) (u : H) (y : Y.V) :
    (∑ g : G, comparisonTerm J k g u ⊗ₜ[ℤ] Y.ρ g y) =
      inductionMap J Y (transferParameter Q (Rep.res J.j Y) k u y) := by
  rw [← Equiv.sum_comp J.ix, Fintype.sum_prod_type, inductionMap_apply,
    transferParameter_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [comparisonTerm, Equiv.symm_apply_apply, TensorProduct.map_tmul]
  change _ ⊗ₜ[ℤ] Y.ρ (J.ix (r,t)) y =
    _ ⊗ₜ[ℤ] Y.ρ (P.proj (J.lift r)) (Y.ρ (J.j t) y)
  rw [← mul_apply_eq_comp, ← map_mul, J.index]

omit [Finite G] [Finite D] [Finite R] in
theorem comparison_cycle {I : Type} (S : Finset I) (u : I → H) (y : I → Y.V)
    (hz : ∑ i ∈ S, ((Rep.res J.j Y).ρ (Q.proj (u i))⁻¹ (y i) - y i) = 0) :
    ∑ i ∈ S, (Y.ρ (P.proj (J.f (u i)))⁻¹ (y i) - y i) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i _
  rw [J.proj, ← map_inv]
  rfl

theorem transfer_comparison (h : Exact P) (k : Exact Q)
    {I : Type} (S : Finset I) (u : I → H) (y : I → Y.V)
    (hz : ∑ i ∈ S, ((Rep.res J.j Y).ρ (Q.proj (u i))⁻¹ (y i) - y i) = 0) :
    (∑ i ∈ S, transferParameter P Y h (J.f (u i)) (y i)) =
      inductionMap J Y (∑ i ∈ S, transferParameter Q (Rep.res J.j Y) k (u i) (y i)) := by
  have hc := transfer_section_independent P Y h S (comparisonSection J)
    (comparison_isSection J) (fun i => J.f (u i)) y (fun g i => comparisonTerm J k g (u i))
    (fun g i => comparison_term_eq J h k g (u i)) (comparison_cycle J Y S u y hz)
  rw [← hc, map_sum]
  exact Finset.sum_congr rfl fun i _ => comparison_term_sum J Y k (u i) (y i)

end
end TorusCFT

#print axioms TorusCFT.conjugate_kernel
#print axioms TorusCFT.comparison_isSection
#print axioms TorusCFT.comparison_term_eq
#print axioms TorusCFT.inductionMap_apply
#print axioms TorusCFT.comparison_term_sum
#print axioms TorusCFT.comparison_cycle
#print axioms TorusCFT.transfer_comparison
