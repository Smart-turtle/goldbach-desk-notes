import Evaluation

/-!
Finite symbol decompositions in C(q) ⊗ Y. The generator at 1 need not
vanish. A vector of the C summand is represented with the offset q(1,1).
-/
open CategoryTheory MonoidalCategory TateCohomology groupCohomology TensorProduct
open scoped TensorProduct
namespace TorusCFT
noncomputable section
variable {G : Type} [Group G] [DecidableEq G]
  (C Y : Rep ℤ G) (q : cocycles₂ C)
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500

def SymbolSum (z : (SplittingModule C q ⊗ Y).V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → C.V) (t : I → G) (y : I → Y.V),
    z = ∑ j : I, symbol C Y q (a j) (t j) (y j)

theorem symbol_single (a : C.V) (t : G) (y : Y.V) :
    SymbolSum C Y q (symbol C Y q a t y) := by
  refine ⟨Unit, inferInstance, fun _ => a, fun _ => t, fun _ => y, ?_⟩
  simp

theorem symbol_zero : SymbolSum C Y q 0 := by
  simpa only [symbol, tmul_zero] using symbol_single C Y q 0 1 0

theorem symbol_add (z w : (SplittingModule C q ⊗ Y).V)
    (hz : SymbolSum C Y q z) (hw : SymbolSum C Y q w) : SymbolSum C Y q (z+w) := by
  obtain ⟨I,hI,a,t,y,rfl⟩ := hz
  obtain ⟨J,hJ,b,u,x,rfl⟩ := hw
  refine ⟨I ⊕ J, inferInstance, Sum.elim a b, Sum.elim t u, Sum.elim y x, ?_⟩
  rw [Fintype.sum_sum_type]
  rfl

theorem symbol_left (a : C.V) (y : Y.V) :
    SymbolSum C Y q ((a,0) ⊗ₜ[ℤ] y) := by
  have e : (((a-q.val (1,1),0) : SplittingCarrier C) + bElt C q 1) = (a,0) := by
    simp [bElt]
  simpa only [symbol, e] using symbol_single C Y q (a-q.val (1,1)) 1 y

theorem symbol_right (f : {g : G // g ≠ 1} →₀ ℤ) (y : Y.V) :
    SymbolSum C Y q ((0,f) ⊗ₜ[ℤ] y) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    change SymbolSum C Y q ((0 : SplittingCarrier C) ⊗ₜ[ℤ] y)
    rw [zero_tmul]; exact symbol_zero C Y q
  | add f g hf hg =>
    have he : ((0,f+g) : SplittingCarrier C) = (0,f)+(0,g) := by simp
    rw [he, add_tmul]
    exact symbol_add C Y q _ _ hf hg
  | single r n =>
    have h : ∃ v : Y.V, ((0,Finsupp.single r n) : SplittingCarrier C) ⊗ₜ[ℤ] y =
        ((0,Finsupp.single r 1) : SplittingCarrier C) ⊗ₜ[ℤ] v := by
      induction n using Int.induction_on with
      | zero =>
        refine ⟨0, ?_⟩
        rw [tmul_zero, Finsupp.single_zero]
        exact zero_tmul _ _
      | succ m ih =>
        obtain ⟨v,h⟩ := ih
        refine ⟨v+y, ?_⟩
        have he : ((0,Finsupp.single r ((m : ℤ)+1)) : SplittingCarrier C) =
            (0,Finsupp.single r (m : ℤ))+(0,Finsupp.single r 1) := by simp
        rw [he, add_tmul, h, tmul_add]
      | pred m ih =>
        obtain ⟨v,h⟩ := ih
        refine ⟨v-y, ?_⟩
        have he : ((0,Finsupp.single r (-(m : ℤ)-1)) : SplittingCarrier C) =
            (0,Finsupp.single r (-(m : ℤ)))-(0,Finsupp.single r 1) := by simp
        rw [he, sub_tmul, h, tmul_sub]
    obtain ⟨v,hv⟩ := h
    rw [hv]
    have hu : ((0,0) : SplittingCarrier C) + bElt C q r.val = (0, Finsupp.single r 1) := by
      change (0 : SplittingCarrier C) + bElt C q r.val = _
      simp [bElt,r.property]
    simpa only [symbol,hu] using symbol_single C Y q 0 r.val v

theorem symbol_spanning (z : (SplittingModule C q ⊗ Y).V) :
    SymbolSum C Y q z := by
  change SplittingCarrier C ⊗[ℤ] Y.V at z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => exact symbol_add C Y q z w hz hw
  | tmul b y =>
    rcases b with ⟨a,f⟩
    have e : ((a,f) : SplittingCarrier C) = (a,0)+(0,f) := by simp
    rw [e, add_tmul]
    exact symbol_add C Y q _ _ (symbol_left C Y q a y) (symbol_right C Y q f y)

variable [Module.Free ℤ Y.V]

theorem tensor_injective :
    Function.Injective (splittingIncl C q ⊗ₘ 𝟙 Y).hom := by
  rw [← Rep.mono_iff_injective, tensorHom_id]
  exact (tnSes2Tensor_shortExact C q Y).mono_f

attribute [local instance] Fintype.ofFinite
variable [Finite G]

theorem invariant_of_lift (x : (C ⊗ Y).V) (z : (SplittingModule C q ⊗ Y).V)
    (hz : (SplittingModule C q ⊗ Y).ρ.norm z = (splittingIncl C q ⊗ₘ 𝟙 Y).hom x) :
    x ∈ (C ⊗ Y).ρ.invariants := by
  rw [Representation.mem_invariants]
  intro g
  apply tensor_injective C Y q
  rw [Rep.hom_comm_apply, ← hz, Representation.self_norm_apply]

theorem transfer_invariant {I : Type} (S : Finset I) (a : I → C.V)
    (t : I → G) (y : I → Y.V)
    (cycle : ∑ j ∈ S, (Y.ρ (t j)⁻¹ (y j) - y j) = 0) :
    (∑ j ∈ S, transferTerm C Y q (a j) (t j) (y j)) ∈ (C ⊗ Y).ρ.invariants :=
  invariant_of_lift C Y q _ _ (norm_chain C Y q S a t y cycle)

end
end TorusCFT
#print axioms TorusCFT.symbol_single
#print axioms TorusCFT.symbol_zero
#print axioms TorusCFT.symbol_add
#print axioms TorusCFT.symbol_left
#print axioms TorusCFT.symbol_right
#print axioms TorusCFT.symbol_spanning
#print axioms TorusCFT.tensor_injective
#print axioms TorusCFT.invariant_of_lift
#print axioms TorusCFT.transfer_invariant
