import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.Topology.Algebra.Valued.WithVal
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.GroupWithZero

/-!
The subgroups of the question, with the given graph-closure definition.
No identification of the graph with a completed Galois action is assumed.
The place index may be arbitrary. Specialize E to AlgebraicClosure F,
M to Fin n → ℤ and P to the DVR valuation subrings of F.
-/
noncomputable section
open Set
namespace TorusPoints
set_option maxHeartbeats 800000

variable {P F E M : Type} [Field F] [Field E] [Algebra F E]
  [AddCommGroup M] [Module ℤ M]
variable (L : IntermediateField F E) (a : (E ≃ₐ[F] E) →* (M ≃ₗ[ℤ] M))
  (W : P → ValuationSubring E)

abbrev K (v : P) := (W v).valuation.Completion
abbrev X (M : Type) := (v : P) → M → (K W v)ˣ
abbrev j (v : P) : E →+* K W v :=
  (UniformSpace.Completion.coeRingHom : WithVal (W v).valuation →+* K W v).comp
    (WithVal.equiv (W v).valuation).symm.toRingHom

def base (F : Type) [Field F] [Algebra F E] (v : P) :=
  closure (range fun t : F => j W v (algebraMap F E t))

def integral (v : P) (x : M → (K W v)ˣ) : Prop :=
  ∀ m, Valued.v (R := K W v) (x m).val = 1

def points (v : P) (x : M → (K W v)ˣ) : Prop :=
  (∀ m m', x (m + m') = x m * x m') ∧
  ∀ (g : (W v).decompositionSubgroup F) (m : M),
    ((x m).val, (x (a g.val m)).val) ∈
      closure (range fun y : L => (j W v y.val, j W v (g.val y.val)))

def rational (x : X W M) : Prop :=
  ∃ b : M → Lˣ, (∀ m m', b (m + m') = b m * b m') ∧
    (∀ (g : E ≃ₐ[F] E) (m : M), g (b m).val.val = (b (a g m)).val.val) ∧
    ∀ v m, (x v m).val = j W v (b m).val.val

def single (v : P) (μ : M →+ ℤ) (t : K W v) (x : X W M) : Prop :=
  (∀ w, w ≠ v → x w = 1) ∧ ∀ m, (x v m).val = t ^ μ m

theorem points_one (v : P) : points L a W v 1 := by
  refine ⟨fun m n => by simp, ?_⟩
  intro g m
  refine subset_closure ⟨1, ?_⟩
  simp

private theorem graph_mul {B R : Type*} [Field B] [Field R] [TopologicalSpace R]
    [ContinuousMul R] (f g : B →+* R) {x x' y y' : R}
    (hx : (x,x') ∈ closure (range fun b => (f b,g b)))
    (hy : (y,y') ∈ closure (range fun b => (f b,g b))) :
    (x*y,x'*y') ∈ closure (range fun b => (f b,g b)) := by
  have h : (x,x')*(y,y') ∈ closure (range fun b => (f b,g b)) := by
    refine map_mem_closure₂ (f := fun u w : R × R => u*w) continuous_mul hx hy ?_
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    refine ⟨b*c, ?_⟩
    exact Prod.ext (map_mul f b c) (map_mul g b c)
  exact h

theorem points_mul {v : P} {x y : M → (K W v)ˣ}
    (hx : points L a W v x) (hy : points L a W v y) :
    points L a W v (x*y) := by
  refine ⟨fun m n => by simp only [Pi.mul_apply, hx.1, hy.1]; exact mul_mul_mul_comm _ _ _ _, ?_⟩
  intro g m
  simp only [Pi.mul_apply, Units.val_mul]
  exact graph_mul (B := L) (R := K W v) (x := (x m).val) (x' := (x (a g.val m)).val)
    (y := (y m).val) (y' := (y (a g.val m)).val) ((j W v).comp L.val.toRingHom)
    (((j W v).comp g.val.toRingEquiv.toRingHom).comp L.val.toRingHom) (hx.2 g m) (hy.2 g m)

theorem points_inv {v : P} {x : M → (K W v)ˣ} (hx : points L a W v x) :
    points L a W v x⁻¹ := by
  refine ⟨fun m n => by simp [hx.1, mul_comm], ?_⟩
  intro g m
  have hc : ContinuousAt (fun u : K W v × K W v => (u.1⁻¹, u.2⁻¹))
      ((x m).val, (x (a g.val m)).val) :=
    (continuousAt_fst.inv₀ (x m).ne_zero).prodMk
      (continuousAt_snd.inv₀ (x (a g.val m)).ne_zero)
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
  refine hc.continuousWithinAt.mem_closure (hx.2 g m) ?_
  rintro _ ⟨b, rfl⟩
  refine ⟨b⁻¹, ?_⟩
  simp

def localGroup (v : P) : Subgroup (M → (K W v)ˣ) where
  carrier := {x | points L a W v x}
  one_mem' := points_one L a W v
  mul_mem' := points_mul L a W
  inv_mem' := points_inv L a W

def adeles : Subgroup (X W M) where
  carrier := {x | (∀ v, points L a W v (x v)) ∧ {v | ¬integral W v (x v)}.Finite}
  one_mem' := by
    refine ⟨fun v => points_one L a W v, ?_⟩
    simp [integral]
  mul_mem' := by
    intro x y hx hy
    refine ⟨fun v => points_mul L a W (hx.1 v) (hy.1 v), (hx.2.union hy.2).subset ?_⟩
    intro v hv
    by_contra h
    have h₁ : integral W v (x v) := by by_contra h'; exact h (Or.inl h')
    have h₂ : integral W v (y v) := by by_contra h'; exact h (Or.inr h')
    apply hv
    intro m
    simp only [Pi.mul_apply, Units.val_mul, map_mul, h₁ m, h₂ m, mul_one]
  inv_mem' := by
    intro x hx
    refine ⟨fun v => points_inv L a W (hx.1 v), hx.2.subset ?_⟩
    intro v hv h
    apply hv
    intro m
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
    rw [map_inv₀, h m, inv_one]

theorem mem_adeles (x : X W M) : x ∈ adeles L a W ↔
    (∀ v, points L a W v (x v)) ∧ {v | ¬integral W v (x v)}.Finite := Iff.rfl

def rationals : Subgroup (adeles L a W) where
  carrier := {x | rational L a W x.val}
  one_mem' := by
    refine ⟨1, fun m n => by simp, fun g m => by simp, fun v m => by simp⟩
  mul_mem' := by
    rintro x y ⟨b,hb,gb,jb⟩ ⟨c,hc,gc,jc⟩
    refine ⟨b*c, ?_, ?_, ?_⟩
    · intro m n
      simp only [Pi.mul_apply, hb, hc]
      exact mul_mul_mul_comm _ _ _ _
    · intro g m
      simp [gb, gc]
    · intro v m
      change (x.val v m * y.val v m).val = j W v ((b m * c m).val.val)
      simp only [Units.val_mul, IntermediateField.coe_mul, map_mul, jb, jc]
  inv_mem' := by
    rintro x ⟨b,hb,gb,jb⟩
    refine ⟨b⁻¹, fun m n => by simp [hb, mul_comm], ?_, ?_⟩
    · intro g m
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
      rw [map_inv₀, gb]
    · intro v m
      simp only [Subgroup.coe_inv, Pi.inv_apply, Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
      rw [map_inv₀, jb]

theorem mem_rationals (x : adeles L a W) :
    x ∈ rationals L a W ↔ rational L a W x.val := Iff.rfl

end TorusPoints
#print axioms TorusPoints.points_one
#print axioms TorusPoints.points_mul
#print axioms TorusPoints.points_inv
#print axioms TorusPoints.mem_adeles
#print axioms TorusPoints.mem_rationals
