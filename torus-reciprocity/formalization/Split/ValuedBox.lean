import PrincipalUnits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
A neighbourhood lemma in the topology of a valued field. There may be
infinitely many coordinates. This applies to all characters in the lattice
at once, without choosing a basis and without replacing the given topology
by a normed-field instance on the domain.
-/
open Filter Topology Set
namespace TorusReuse

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
  {K Γ k : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [MulArchimedean Γ] [Valued K Γ] [CharP K p]
  [NormedField k] [NormedAlgebra ℚ_[l] k]

theorem frobenius_valued {x : K} (hx : Valued.v (x-1) < 1) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  have h := (Valued.tendsto_zero_pow_of_v_lt_one hx).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
  simpa only [Function.comp_def, sub_pow_char_pow, one_pow, sub_add_cancel,
    zero_add] using h.add_const 1

theorem valued_box {X I : Type*} [Monoid X] [TopologicalSpace X] (hne : p ≠ l)
    (a : I → X →* K) (ha : IsInducing (fun x i => a i x))
    (f : X →* k) (hf : Continuous f) :
    ∃ N : Set K, IsOpen N ∧ (1 : K) ∈ N ∧
      ∀ x : X, (∀ i, a i x ∈ N) → f x = 1 := by
  have hsmall : {x | ‖f x - 1‖ < 1} ∈ 𝓝 (1 : X) :=
    (isOpen_lt (hf.sub continuous_const |>.norm) continuous_const).mem_nhds (by simp)
  rw [ha.nhds_eq_comap] at hsmall
  obtain ⟨S,hS,hsub⟩ := mem_comap.mp hsmall
  rw [nhds_pi] at hS
  obtain ⟨J,hJ,t,ht,hJS⟩ := Filter.mem_pi.mp hS
  have hT : (⋂ i ∈ J, t i) ∈ 𝓝 (1 : K) :=
    (biInter_mem hJ).mpr (fun i _ => by simpa using ht i)
  have hB : IsOpen {x : K | Valued.v (x-1) < 1} := by
    simpa only [Set.preimage_ofPred_eq, Valuation.restrict_lt_one_iff] using
      (Valued.isOpen_ball K 1).preimage (show Continuous fun x : K => x-1 from
        continuous_id.sub continuous_const)
  obtain ⟨N,hN,hopen,h1⟩ := mem_nhds_iff.mp
    (inter_mem hT (hB.mem_nhds (show (1:K) ∈ {x : K | Valued.v (x-1) < 1} by simp)))
  refine ⟨N,hopen,h1,?_⟩
  intro x hx
  have hfx : ‖f x-1‖ < 1 := hsub (hJS (show (fun i => a i x) ∈ J.pi t from
    fun i hi => mem_iInter₂.mp (hN (hx i)).1 i hi))
  apply elladic_unit_eq_one hne hfx
  have hxp : Tendsto (fun n : ℕ => x^(p^n)) atTop (𝓝 1) := by
    apply ha.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Function.comp_apply, map_pow, map_one] using
      (frobenius_valued (p := p) (x := a i x) (hN (hx i)).2)
  simpa only [Function.comp_def, map_pow, map_one] using (hf.tendsto 1).comp hxp

/-- A subgroup of a full product of unit groups, with the subspace topology. -/
theorem subgroup_valued_box {I : Type*} (H : Subgroup (I → Kˣ)) (hne : p ≠ l)
    (f : H →* kˣ) (hf : Continuous f) :
    ∃ N : Set K, IsOpen N ∧ (1 : K) ∈ N ∧
      ∀ x : H, (∀ i, (x.val i).val ∈ N) → f x = 1 := by
  let a (i : I) : H →* K := ⟨⟨fun x => (x.val i).val, rfl⟩, fun _ _ => rfl⟩
  have ha : IsInducing (fun x i => a i x) :=
    (IsInducing.piMap (fun _ : I => (Units.isEmbedding_val₀ (G₀ := K)).isInducing)).comp
      IsEmbedding.subtypeVal.isInducing
  obtain ⟨N,hN,h1,hg⟩ := valued_box hne a ha ((Units.coeHom k).comp f)
    (Units.continuous_val.comp hf)
  exact ⟨N,hN,h1,fun x hx => Units.ext (hg x hx)⟩

end TorusReuse
#print axioms Valued.tendsto_zero_pow_of_v_lt_one
#print axioms TorusReuse.frobenius_valued
#print axioms TorusReuse.valued_box
#print axioms TorusReuse.subgroup_valued_box
