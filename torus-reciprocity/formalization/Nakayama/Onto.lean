import Spanning

/-!
Surjectivity of the explicit bar transfer. This is an existence theorem for
finite cycles, not an identification of the quotient by bar boundaries.
Projecting the defect onto a non-identity coordinate forces the boundary to
vanish. If there is no such coordinate, every chain is a cycle.
-/
open CategoryTheory MonoidalCategory TateCohomology groupCohomology TensorProduct
open scoped TensorProduct
namespace TorusCFT
noncomputable section
attribute [local instance] Fintype.ofFinite
variable {G : Type} [Group G] [DecidableEq G] (C Y : Rep ℤ G) (q : cocycles₂ C)
set_option maxHeartbeats 2100000
set_option maxRecDepth 3500

def coordinate (r : {r : G // r ≠ 1}) : SplittingCarrier C →ₗ[ℤ] ℤ :=
  let f : SplittingCarrier C →+ ℤ := AddMonoidHom.mk' (fun z => z.2 r) (fun _ _ => rfl)
  { toFun := f
    map_add' := map_add f
    map_smul' := fun n a => by
      simpa only [RingHom.id_apply, Int.cast_id] using map_intCast_smul f ℤ ℤ n a }

def readSymbol (r : {r : G // r ≠ 1}) : (SplittingModule C q ⊗ Y).V →ₗ[ℤ] Y.V :=
  (TensorProduct.lid ℤ Y.V).toLinearMap.comp
    (TensorProduct.map (coordinate C r) (LinearMap.id : Y.V →ₗ[ℤ] Y.V))

theorem read_tmul (r : {r : G // r ≠ 1}) (z : SplittingCarrier C) (y : Y.V) :
    readSymbol C Y q r (z ⊗ₜ[ℤ] y) = z.2 r • y := by
  rw [readSymbol, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul]
  exact int_smul_eq_zsmul Y.hV2 (z.2 r) y

theorem read_inclusion (r : {r : G // r ≠ 1}) (x : (C ⊗ Y).V) :
    readSymbol C Y q r ((splittingIncl C q ⊗ₘ 𝟙 Y).hom x) = 0 := by
  change C.V ⊗[ℤ] Y.V at x
  induction x using TensorProduct.inductionOn with
  | tmul a y => rw [incl_tensor, read_tmul]; simp
  | add x z hx hz => rw [map_add, map_add, hx, hz, add_zero]

variable [Finite G]

theorem read_section (r : {r : G // r ≠ 1}) (y : Y.V) :
    readSymbol C Y q r (sectionSum C Y q y) = Y.ρ r.val y := by
  rw [sectionSum, map_sum, Finset.sum_eq_single r.val]
  · rw [read_tmul]
    simp [bElt,r.property]
  · intro s _ h
    rw [read_tmul]
    by_cases hs : s = 1
    · simp [bElt,hs]
    · have e : (⟨s,hs⟩ : {g : G // g ≠ 1}) ≠ r := fun he => h (congrArg Subtype.val he)
      simp [bElt, hs, Finsupp.single_eq_of_ne e.symm]
  · simp

/-- The boundary is forced to vanish by a norm lift landing in C ⊗ Y. -/
theorem cycle_of_lift {I : Type} (S : Finset I) (a : I → C.V)
    (t : I → G) (y : I → Y.V) (x : (C ⊗ Y).V)
    (hz : (SplittingModule C q ⊗ Y).ρ.norm (∑ j ∈ S, symbol C Y q (a j) (t j) (y j)) =
      (splittingIncl C q ⊗ₘ 𝟙 Y).hom x) :
    (∑ j ∈ S, (Y.ρ (t j)⁻¹ (y j) - y j)) = 0 := by
  by_cases h : ∃ r : G, r ≠ 1
  · obtain ⟨r,hr⟩ := h
    rw [norm_chain_defect] at hz
    have e := congrArg (readSymbol C Y q ⟨r,hr⟩) hz
    rw [map_add, read_inclusion, zero_add, read_section, read_inclusion] at e
    have e' := congrArg (Y.ρ r⁻¹) e
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
      map_zero] at e'
    exact e'
  · push Not at h
    apply Finset.sum_eq_zero
    intro i _
    rw [h (t i), inv_one, map_one, one_apply_eq_self, sub_self]

omit [DecidableEq G] in
theorem norm_onto (V : Rep ℤ G) [IsIso (normCoinvariantsToInvariants V)]
    (x : V.ρ.invariants) : ∃ z : V.V, V.ρ.norm z = x.val := by
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective (normCoinvariantsToInvariants V)).mp
    inferInstance x
  obtain ⟨z,rfl⟩ := Representation.Coinvariants.mk_surjective V.ρ u
  refine ⟨z, (normCoinvariantsToInvariants_coinvariantsMk V z).symm.trans ?_⟩
  exact congrArg Subtype.val hu

variable [Module.Free ℤ Y.V]
/-- Every invariant tensor is the explicit transfer of a finite cycle. -/
theorem transfer_onto [IsIso (normCoinvariantsToInvariants (SplittingModule C q ⊗ Y))]
    (x : (C ⊗ Y).ρ.invariants) :
    ∃ (I : Type) (_ : Fintype I) (a : I → C.V) (t : I → G) (y : I → Y.V),
      (∑ j : I, (Y.ρ (t j)⁻¹ (y j) - y j)) = 0 ∧
      x.val = ∑ j : I, transferTerm C Y q (a j) (t j) (y j) := by
  let v := ((Rep.invariantsFunctor ℤ G).map (splittingIncl C q ⊗ₘ 𝟙 Y)).hom x
  obtain ⟨z,hz⟩ := norm_onto (SplittingModule C q ⊗ Y) v
  obtain ⟨I,hI,a,t,y,rfl⟩ := symbol_spanning C Y q z
  have h := cycle_of_lift C Y q Finset.univ a t y x.val hz
  exact ⟨I,hI,a,t,y,h,tensor_injective C Y q (hz.symm.trans (norm_chain C Y q _ a t y h))⟩

end
end TorusCFT
#print axioms TorusCFT.read_tmul
#print axioms TorusCFT.read_inclusion
#print axioms TorusCFT.read_section
#print axioms TorusCFT.cycle_of_lift
#print axioms TorusCFT.norm_onto
#print axioms TorusCFT.transfer_onto
