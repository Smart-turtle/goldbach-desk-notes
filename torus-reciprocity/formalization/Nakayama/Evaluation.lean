import Formula

/-!
A character on the invariant tensor and its value on the transfer of every
cycle. The input includes an isomorphism property for the actual norm. The
Tate–Nakayama theorem and the arithmetic fundamental class supply this below
and in the dependent arithmetic file.
-/
open CategoryTheory MonoidalCategory TateCohomology groupCohomology
open scoped TensorProduct
namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite
variable {G : Type} [Group G] [Finite G]
set_option maxHeartbeats 2800000
set_option maxRecDepth 3600

theorem inverse_norm_value (V : Rep ℤ G) [IsIso (normCoinvariantsToInvariants V)]
    (x : V.ρ.invariants) (z : V.V) (hz : V.ρ.norm z = x.val) :
    (inv (normCoinvariantsToInvariants V)).hom x = Representation.Coinvariants.mk V.ρ z := by
  let N := normCoinvariantsToInvariants V
  let u := ((Rep.coinvariantsMk ℤ G).app V).hom z
  have e : N.hom u = x := Subtype.ext ((normCoinvariantsToInvariants_coinvariantsMk V z).trans hz)
  rw [← e]
  have h := congrArg (fun f => ModuleCat.Hom.hom f u) (IsIso.hom_inv_id N)
  exact h

variable [DecidableEq G]
  {E D : Type} [Group E] [AddCommGroup D] {C : Rep ℤ G} {q : cocycles₂ C}
  (P : Presentation C q E) (Y : Rep ℤ G) (c : E → Y.V →ₗ[ℤ] D) (hc : Crossed P Y c)
  [IsIso (normCoinvariantsToInvariants (SplittingModule C q ⊗ Y))]

/-- No divisibility or torsion-freeness assumption on the output group is needed. -/
def invariantPairing (hc : Crossed P Y c) :
    (Rep.invariantsFunctor ℤ G).obj (C ⊗ Y) ⟶ ModuleCat.of ℤ D :=
  (Rep.invariantsFunctor ℤ G).map (splittingIncl C q ⊗ₘ 𝟙 Y) ≫
    inv (normCoinvariantsToInvariants (SplittingModule C q ⊗ Y)) ≫ parameterFunctional P Y c hc

include hc in
theorem pairing_lift (x : (C ⊗ Y).ρ.invariants) (z : (SplittingModule C q ⊗ Y).V)
    (hz : (SplittingModule C q ⊗ Y).ρ.norm z =
      (splittingIncl C q ⊗ₘ 𝟙 Y).hom x.val) :
    (invariantPairing P Y c hc).hom x = (parameterFunctional P Y c hc).hom
      (Representation.Coinvariants.mk (SplittingModule C q ⊗ Y).ρ z) := by
  let v := ((Rep.invariantsFunctor ℤ G).map (splittingIncl C q ⊗ₘ 𝟙 Y)).hom x
  change (parameterFunctional P Y c hc).hom
    ((inv (normCoinvariantsToInvariants (SplittingModule C q ⊗ Y))).hom v) = _
  rw [inverse_norm_value _ v z hz]

include hc in
theorem pairing_single (a : C.V) (t : G) (y : Y.V) (hy : Y.ρ t y = y)
    (x : (C ⊗ Y).ρ.invariants) (hx : x.val = transferTerm C Y q a t y) :
    (invariantPairing P Y c hc).hom x = c (P.i a * P.s t) y := by
  rw [pairing_lift P Y c hc x (symbol C Y q a t y) (by rw [hx, norm_symbol C Y q a t y hy])]
  exact parameterFunctional_value P Y c hc a t y

include hc in
theorem pairing_cycle {I : Type} (S : Finset I) (a : I → C.V)
    (t : I → G) (y : I → Y.V)
    (cycle : ∑ j ∈ S, (Y.ρ (t j)⁻¹ (y j) - y j) = 0)
    (x : (C ⊗ Y).ρ.invariants)
    (hx : x.val = ∑ j ∈ S, transferTerm C Y q (a j) (t j) (y j)) :
    (invariantPairing P Y c hc).hom x = ∑ j ∈ S, c (P.i (a j) * P.s (t j)) (y j) := by
  have h := norm_chain C Y q S a t y cycle
  rw [← hx] at h
  rw [pairing_lift P Y c hc x _ h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => parameterFunctional_value P Y c hc (a j) (t j) (y j)

end
end TorusCFT

#print axioms TorusCFT.inverse_norm_value
#print axioms TorusCFT.invariantPairing
#print axioms TorusCFT.pairing_lift
#print axioms TorusCFT.pairing_single
#print axioms TorusCFT.pairing_cycle
