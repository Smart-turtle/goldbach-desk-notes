import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.Commutator.Basic

/-!
Abstract continuous descent from the absolute to the relative Weil group.
Take W = W_F and K = W_K. The statement requires no classification theorem
for the relative extension, and no topology on the lattice Y.
-/

open scoped commutatorElement Topology
namespace TorusReuse

variable {W Y D : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [CommGroup D] [TopologicalSpace D]

/-- The geometric kernel is open in the Weil topology. A crossed homomorphism
continuous there in each coordinate is continuous everywhere. -/
theorem cocycle_continuous [IsTopologicalGroup D]
    (S : Set W) (ho : IsOpen S) (h1 : (1 : W) ∈ S)
    (r : W → Y → Y) (c : W → Y → D)
    (h : ∀ a b y, c (a*b) y = c a y * c b (r a y))
    (hc : ∀ y, ContinuousOn (fun w => c w y) S) (y : Y) :
    Continuous (fun w => c w y) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have h' : ContinuousAt (fun w => c w (r g y)) (g⁻¹ * g) := by
    rw [inv_mul_cancel]
    exact (hc _).continuousAt (ho.mem_nhds h1)
  have e : (fun w => c w y) = fun w => c g y * c (g⁻¹ * w) (r g y) := by
    funext w
    rw [← h, mul_inv_cancel_left]
  rw [e]
  exact continuousAt_const.mul (h'.comp (f := fun w => g⁻¹ * w)
    (continuousAt_const.mul continuousAt_id))

def closedDerived (K : Subgroup W) : Subgroup W := ⁅K,K⁆.topologicalClosure

instance closedDerived_normal (K : Subgroup W) [K.Normal] : (closedDerived K).Normal :=
  Subgroup.is_normal_topologicalClosure ⁅K,K⁆

theorem closedDerived_le (K : Subgroup W) (hK : IsClosed (K : Set W)) :
    closedDerived K ≤ K := by
  exact closure_minimal (show (⁅K,K⁆ : Subgroup W) ≤ K from
    Subgroup.commutator_le_of_le le_rfl le_rfl) hK

variable [T2Space D]

/-- Whenever K acts trivially, the closed derived subgroup of K is killed.
The closure is taken in W. -/
theorem cocycle_kills_derived (K : Subgroup W) (hK : IsClosed (K : Set W))
    (r : W → Y → Y) (triv : ∀ k ∈ K, ∀ y, r k y = y)
    (c : W → Y → D) (hc : ∀ y, Continuous (fun g => c g y))
    (h : ∀ a b y, c (a*b) y = c a y * c b (r a y))
    (y : Y) {u : W} (hu : u ∈ closedDerived K) : c u y = 1 := by
  have cm (a b : W) (ha : a ∈ K) : c (a*b) y = c a y * c b y := by
    rw [h, triv a ha]
  have co : c 1 y = 1 := by
    have e := cm 1 1 K.one_mem
    rw [one_mul] at e
    exact (mul_left_cancel (show c 1 y * c 1 y = c 1 y * 1 by
      rw [← e, mul_one]))
  have ci (a : W) (ha : a ∈ K) : c a⁻¹ y = (c a y)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← cm _ _ ha, mul_inv_cancel, co])
  let L : Subgroup W :=
    { carrier := {a | a ∈ K ∧ c a y = 1}
      one_mem' := ⟨K.one_mem, co⟩
      mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by
        rw [cm _ _ ha.1, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by rw [ci _ ha.1, ha.2, inv_one]⟩ }
  have hL : ⁅K,K⁆ ≤ L := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    refine ⟨(Subgroup.commutator_le_of_le (K := K) le_rfl le_rfl)
      (Subgroup.commutator_mem_commutator ha hb), ?_⟩
    rw [commutatorElement_def, cm _ _ (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)),
      cm _ _ (K.mul_mem ha hb), cm _ _ ha, ci a ha, ci b hb]
    rw [mul_right_comm (c a y) (c b y), mul_inv_cancel, one_mul, mul_inv_cancel]
  have hclosed : IsClosed (L : Set W) :=
    hK.inter (isClosed_eq (hc y) continuous_const)
  have hu' : u ∈ L := closure_minimal (show (⁅K,K⁆ : Subgroup W) ≤ L from hL) hclosed hu
  exact hu'.2

/-- Simultaneous factorization of the right lattice action and the cocycle.
Both the crossed law and additivity in the lattice variable survive. -/
theorem relative_cocycle [AddCommGroup Y]
    (K : Subgroup W) [K.Normal] (hK : IsClosed (K : Set W))
    (r : W → Y → Y) (mulR : ∀ a b y, r (a*b) y = r b (r a y))
    (triv : ∀ k ∈ K, ∀ y, r k y = y)
    (c : W → Y → D) (hc : ∀ y, Continuous (fun g => c g y))
    (h : ∀ a b y, c (a*b) y = c a y * c b (r a y))
    (ha : ∀ a y z, c a (y + z) = c a y * c a z) :
    ∃ (s : W ⧸ closedDerived K → Y → Y) (d : W ⧸ closedDerived K → Y → D),
      (∀ g y, s (QuotientGroup.mk g) y = r g y) ∧
      (∀ g y, d (QuotientGroup.mk g) y = c g y) ∧
      (∀ y, Continuous (fun g => d g y)) ∧
      (∀ a b y, s (a*b) y = s b (s a y)) ∧
      (∀ a b y, d (a*b) y = d a y * d b (s a y)) ∧
      (∀ a y z, d a (y + z) = d a y * d a z) := by
  let q := QuotientGroup.mk' (closedDerived K)
  obtain ⟨f, hf⟩ := (QuotientGroup.mk'_surjective (closedDerived K)).hasRightInverse
  have hk (g : W) : f (q g) / g ∈ closedDerived K :=
    QuotientGroup.eq_iff_div_mem.mp (hf (q g))
  let s := fun x => r (f x)
  let d := fun x => c (f x)
  have hs (g : W) (y : Y) : s (q g) y = r g y := by
    have e := mulR (f (q g) / g) g y
    rw [div_mul_cancel, triv _ (closedDerived_le K hK (hk g))] at e
    exact e
  have hd (g : W) (y : Y) : d (q g) y = c g y := by
    have e := h (f (q g) / g) g y
    rw [div_mul_cancel, cocycle_kills_derived K hK r triv c hc h y (hk g),
      triv _ (closedDerived_le K hK (hk g)), one_mul] at e
    exact e
  refine ⟨s, d, hs, hd, ?_, ?_, ?_, fun x => ha (f x)⟩
  · intro y
    apply (QuotientGroup.isQuotientMap_mk (closedDerived K)).continuous_iff.mpr
    change Continuous (fun g => d (q g) y)
    simpa only [hd] using (show Continuous (fun g => c g y) from hc y)
  · intro a b y
    obtain ⟨g, rfl⟩ := (QuotientGroup.mk'_surjective (closedDerived K)) a
    obtain ⟨k, rfl⟩ := (QuotientGroup.mk'_surjective (closedDerived K)) b
    change s (q g * q k) y = s (q k) (s (q g) y)
    rw [← map_mul, hs, hs, hs, mulR]
  · intro a b y
    obtain ⟨g, rfl⟩ := (QuotientGroup.mk'_surjective (closedDerived K)) a
    obtain ⟨k, rfl⟩ := (QuotientGroup.mk'_surjective (closedDerived K)) b
    change d (q g * q k) y = d (q g) y * d (q k) (s (q g) y)
    rw [← map_mul, hd, hd, hd, hs, h]

end TorusReuse

#print axioms TorusReuse.cocycle_continuous
#print axioms TorusReuse.closedDerived_le
#print axioms TorusReuse.cocycle_kills_derived
#print axioms TorusReuse.relative_cocycle
