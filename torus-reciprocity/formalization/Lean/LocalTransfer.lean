import Cycle
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Basic

/-!
Local specialization of the bar transfer formula. Use additive notation for
the target of the cocycle. The map to the integers is the geometric degree.
The input h is the order of Frobenius on the unramified splitting field.
This file only uses the explicit transfer formula, not local class field theory.
-/
namespace TorusReuse

variable {W Y D : Type*} [Group W] [AddCommGroup Y] [AddCommGroup D]

/-- The factor in the kernel after right multiplication by g, with
coset representatives 1, τ, ..., τ^(h-1). -/
def factor (deg : W →* Multiplicative ℤ) (τ g : W) (h i : ℕ) : W :=
  τ ^ (i : ℤ) * g * (τ ^ (((i : ℤ) + (deg g).toAdd) % (h : ℤ)))⁻¹

/-- The relative degree of each actual factor is the Euclidean carry.
No restriction is made on the sign of the original degree. -/
theorem factor_degree (deg : W →* Multiplicative ℤ) (τ : W)
    (ht : (deg τ).toAdd = 1) (g : W) {h : ℕ} (hh : 0 < h) (i : ℕ) :
    (deg (factor deg τ g h i)).toAdd / (h : ℤ) =
      ((i : ℤ) + (deg g).toAdd) / (h : ℤ) := by
  have hp : (0 : ℤ) < h := by omega
  simp only [factor, map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv,
    toAdd_zpow, ht, zsmul_eq_mul, mul_one]
  let b := (i : ℤ) + (deg g).toAdd
  change (b + -(b % (h : ℤ))) / (h : ℤ) = b / (h : ℤ)
  rw [show b + -(b % (h : ℤ)) = (b / (h : ℤ)) * h by
    have := Int.emod_add_ediv_mul b (h : ℤ)
    omega]
  exact Int.mul_ediv_cancel _ hp.ne'

/-- This finite sum is the valuation after bar transfer.
The factor in the kernel has normalized valuation degree divided by h. -/
def transferVal (deg : W →* Multiplicative ℤ) (τ : W) (h : ℕ) (orb : Y → ℤ → Y)
    (y : Y) (g : W) : Y :=
  ∑ i ∈ Finset.range h, ((deg (factor deg τ g h i)).toAdd / (h : ℤ)) • orb y i

/-- Elements having the same degree give equal cocycle values. -/
theorem unramified_equal {deg : W →* Multiplicative ℤ}
    {orb : Y → ℤ → Y} {c : W → Y →+ D}
    (crossed : ∀ g k y, c (g*k) y = c g y + c k (orb y (-(deg g).toAdd)))
    (unit : ∀ g, (deg g).toAdd = 0 → ∀ y, c g y = 0)
    {a b : W} (he : (deg a).toAdd = (deg b).toAdd) (y : Y) :
    c a y = c b y := by
  have hz : (deg (b⁻¹ * a)).toAdd = 0 := by simp [he]
  calc
    c a y = c (b * (b⁻¹ * a)) y := by rw [mul_inv_cancel_left]
    _ = c b y := by rw [crossed, unit _ hz, add_zero]

/-- The value of a finite 1-cycle is the cocycle evaluated on its transferred
valuation. One may use any degree-one lift for the output. -/
theorem unramified_transfer {I : Type*} (s : Finset I)
    (deg : W →* Multiplicative ℤ) (τ : W) (ht : (deg τ).toAdd = 1)
    {h : ℕ} (hh : 0 < h) (orb : Y → ℤ → Y)
    (period : ∀ y, Function.Periodic (orb y) (h : ℤ))
    (at_zero : ∀ y, orb y 0 = y) (c : W → Y →+ D)
    (crossed : ∀ g k y, c (g*k) y = c g y + c k (orb y (-(deg g).toAdd)))
    (unit : ∀ g, (deg g).toAdd = 0 → ∀ y, c g y = 0)
    (y : I → Y) (g : I → W)
    (cycle : ∑ i ∈ s, (orb (y i) (-(deg (g i)).toAdd) - y i) = 0)
    (γ : W) (hγ : (deg γ).toAdd = 1) :
    ∑ i ∈ s, c (g i) (y i) = c γ (∑ i ∈ s, transferVal deg τ h orb (y i) (g i)) := by
  have hd (m : ℤ) : (deg (τ ^ m)).toAdd = m := by
    simp [ht]
  let z := fun (i : I) (m : ℤ) => c (τ ^ m) (y i)
  have h0 (i : I) : z i 0 = 0 := unit _ (hd 0) _
  have step (i : I) (m : ℤ) : z i (m+1) = z i m + c τ (orb (y i) (-m)) := by
    dsimp only [z]
    rw [zpow_add, zpow_one, crossed, hd]
  have hs (i : I) : c (g i) (y i) = z i (deg (g i)).toAdd :=
    unramified_equal crossed unit (hd _).symm _
  have hv (i : I) : transferVal deg τ h orb (y i) (g i) =
      weightedCarry h (orb (y i)) (deg (g i)).toAdd := by
    simp only [transferVal, weightedCarry, factor_degree deg τ ht _ hh]
  simp_rw [hs, hv]
  rw [unramified_equal crossed unit (hγ.trans ht.symm)]
  exact cycle_evaluation s h hh y (fun i => orb (y i)) (fun i => (deg (g i)).toAdd)
    (fun i => period (y i)) (fun i => at_zero (y i)) (c τ) z h0 step cycle

end TorusReuse
#print axioms TorusReuse.factor_degree
#print axioms TorusReuse.unramified_equal
#print axioms TorusReuse.unramified_transfer
