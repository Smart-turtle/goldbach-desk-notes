import FiniteGroupTateCohomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
This is the algebraic norm step of (2), conditional only on its two
Tate vanishing inputs. It is not an assertion about the arithmetic
coefficients until those inputs have been furnished for them.
-/

open CategoryTheory CategoryTheory.Limits FiniteGroupTateCohomology
namespace TorusReuse

universe u
variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
variable (V : Rep R G)

theorem norm_isIso_of_vanishing
    (hneg : IsZero (tateCohomology V (-1)))
    (hzero : IsZero (tateCohomology V 0)) :
    IsIso (normFromCoinvariants V) := by
  let _ : Mono (normFromCoinvariants V) :=
    Preadditive.mono_of_isZero_kernel _
      (hneg.of_iso (tateCohomologyNegOneIsoKernelNorm V).symm)
  let _ : Epi (normFromCoinvariants V) :=
    Preadditive.epi_of_isZero_cokernel _
      (hzero.of_iso (tateCohomologyZeroIsoCokernelNorm V).symm)
  exact isIso_of_mono_of_epi _

theorem norm_isIso_iff :
    IsIso (normFromCoinvariants V) ↔
    IsZero (tateCohomology V (-1)) ∧ IsZero (tateCohomology V 0) := by
  constructor
  · intro h
    let _ : IsIso (normFromCoinvariants V) := h
    exact ⟨(isZero_kernel_of_mono (normFromCoinvariants V)).of_iso
      (tateCohomologyNegOneIsoKernelNorm V),
      (isZero_cokernel_of_epi (normFromCoinvariants V)).of_iso
      (tateCohomologyZeroIsoCokernelNorm V)⟩
  · exact fun h => norm_isIso_of_vanishing V h.1 h.2

/-- Any linear character on the coinvariants extends uniquely across
the norm. Use additive notation also for the target. -/
theorem descend_norm
    (hneg : IsZero (tateCohomology V (-1)))
    (hzero : IsZero (tateCohomology V 0))
    {D : ModuleCat R} (c : (Rep.coinvariantsFunctor R G).obj V ⟶ D) :
    ∃! f : (Rep.invariantsFunctor R G).obj V ⟶ D,
      normFromCoinvariants V ≫ f = c := by
  let _ := norm_isIso_of_vanishing V hneg hzero
  refine ⟨inv (normFromCoinvariants V) ≫ c, by simp, ?_⟩
  intro g hg
  exact (cancel_epi (normFromCoinvariants V)).mp (by simpa using hg)
end TorusReuse

#print axioms TorusReuse.norm_isIso_of_vanishing
#print axioms TorusReuse.norm_isIso_iff
#print axioms TorusReuse.descend_norm
