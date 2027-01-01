import Compare

/-!
The local pullback of the global character is the character built from the
restricted parameter. This uses the transfer calculation and the surjectivity
proved for the local splitting module, not an inverse-square hypothesis.
-/
open CategoryTheory MonoidalCategory groupCohomology TateCohomology
namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite
variable {G E D H B : Type} [Group G] [Group E] [Group D] [Group H] [AddCommGroup B]
  {C : Rep.{0} ℤ G} {q : cocycles₂ C} {A : Rep.{0} ℤ D} {d : cocycles₂ A}
  (P : Presentation C q E) (Y : Rep.{0} ℤ G) (c : E → Y.V →ₗ[ℤ] B)
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

section
variable [Finite G] [DecidableEq G]
  [IsIso (normCoinvariantsToInvariants (SplittingModule C q ⊗ Y))]

theorem pairing_on_terms (h : Exact P) (hc : Crossed P Y c)
    {I : Type} (S : Finset I) (u : I → E) (y : I → Y.V)
    (hz : ∑ i ∈ S, (Y.ρ (P.proj (u i))⁻¹ (y i) - y i) = 0)
    (x : (C ⊗ Y).ρ.invariants)
    (hx : x.val = ∑ i ∈ S, transferParameter P Y h (u i) (y i)) :
    (invariantPairing P Y c hc).hom x = ∑ i ∈ S, c (u i) (y i) := by
  rw [pairing_cycle P Y c hc S (fun i => first P h (u i)) (fun i => P.proj (u i)) y hz x hx]
  exact Finset.sum_congr rfl fun i _ => by rw [decompose]

end

variable {P Y c} {Q : Presentation A d H} {R : Type} (J : Comparison P Q R)

theorem restricted_crossed (hc : Crossed P Y c) :
    Crossed Q (Rep.res J.j Y) (fun u => c (J.f u)) := by
  intro u v y
  have e := hc (J.f u) (J.f v) y
  rw [J.proj] at e
  rw [← map_mul] at e
  exact e

variable [Finite G] [Finite D] [Finite R] [DecidableEq G] [DecidableEq D]
  (Y : Rep.{0} ℤ G) [Module.Free ℤ Y.V]
  [IsIso (normCoinvariantsToInvariants (SplittingModule A d ⊗ Rep.res J.j Y))]

theorem induction_invariant (h : Exact P) (k : Exact Q)
    (x : (A ⊗ Rep.res J.j Y).ρ.invariants) :
    inductionMap J Y x.val ∈ (C ⊗ Y).ρ.invariants := by
  obtain ⟨I,hI,a,t,y,hz,hx⟩ := transfer_onto A (Rep.res J.j Y) d x
  let u := fun i => Q.i (a i) * Q.s (t i)
  have hu (i : I) : Q.proj (u i) = t i := by
    simp only [u, map_mul, Q.proj_kernel, Q.proj_section, one_mul]
  have hu' : ∑ i : I, ((Rep.res J.j Y).ρ (Q.proj (u i))⁻¹ (y i) - y i) = 0 := by
    simp_rw [hu]; exact hz
  have e : x.val = ∑ i : I, transferParameter Q (Rep.res J.j Y) k (u i) (y i) := by
    rw [hx]
    exact Finset.sum_congr rfl fun i _ => (transferParameter_factor Q k (Rep.res J.j Y) _ _ _).symm
  rw [e, ← transfer_comparison J Y h k Finset.univ u y hu']
  exact transfer_invariant C Y q Finset.univ (fun i => first P h (J.f (u i)))
    (fun i => P.proj (J.f (u i))) y (comparison_cycle J Y _ _ _ hu')

variable [IsIso (normCoinvariantsToInvariants (SplittingModule C q ⊗ Y))]

theorem pairing_restriction (h : Exact P) (k : Exact Q)
    {c : E → Y.V →ₗ[ℤ] B} (hc : Crossed P Y c)
    (x : (A ⊗ Rep.res J.j Y).ρ.invariants) (X : (C ⊗ Y).ρ.invariants)
    (hX : X.val = inductionMap J Y x.val) :
    (invariantPairing P Y c hc).hom X =
    (invariantPairing Q (Rep.res J.j Y) (fun u => c (J.f u)) (restricted_crossed J hc)).hom x := by
  obtain ⟨I,hI,a,t,y,hz,hx⟩ := transfer_onto A (Rep.res J.j Y) d x
  let u := fun i => Q.i (a i) * Q.s (t i)
  have hu (i : I) : Q.proj (u i) = t i := by
    simp only [u, map_mul, Q.proj_kernel, Q.proj_section, one_mul]
  have hu' : ∑ i : I, ((Rep.res J.j Y).ρ (Q.proj (u i))⁻¹ (y i) - y i) = 0 := by
    simp_rw [hu]; exact hz
  have e : x.val = ∑ i : I, transferParameter Q (Rep.res J.j Y) k (u i) (y i) := by
    rw [hx]
    exact Finset.sum_congr rfl fun i _ => (transferParameter_factor Q k (Rep.res J.j Y) _ _ _).symm
  rw [e, ← transfer_comparison J Y h k Finset.univ u y hu'] at hX
  rw [pairing_on_terms P Y c h hc Finset.univ (fun i => J.f (u i)) y
       (comparison_cycle J Y _ _ _ hu') X hX,
      pairing_on_terms Q (Rep.res J.j Y) _ k (restricted_crossed J hc) Finset.univ u y hu' x e]

end
end TorusCFT
#print axioms TorusCFT.pairing_on_terms
#print axioms TorusCFT.restricted_crossed
#print axioms TorusCFT.induction_invariant
#print axioms TorusCFT.pairing_restriction
