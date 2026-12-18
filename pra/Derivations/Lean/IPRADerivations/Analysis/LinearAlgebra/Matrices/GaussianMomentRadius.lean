import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixMoment

/-! # Entrywise tolerances for a sampled second moment

For a full scan of length N = J I, an entry bound A/B costs a factor
I s A²/B² in the second moment normalized by the sample size J and
matrix dimension s. No positivity of the cardinalities is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalClearedSums (uniform_sum_le)
open RationalEnergyComparison (rescale_upper)
open RationalFiniteSum (subst_term)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T : PTm 2}
  {s N J I t A B D a : PTm n}

theorem secondMoment_of_bounds (h : Γ ⊢[PRAAx] levelBounds T s N t D a) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (secondMoment T s N t)) (natCode (N*a)) := by
  apply uniform_sum_le
  ipra_enter [hi] using [subst_rationalLE,subst_multiply,subst_natCode,subst_term]
  exact rationalLE_congr (multiply_congr (.eqRefl _) (levelEnergy_at _ _ _ _).eqSymm) (.eqRefl _)
    (h.allOpen.wk.impE hi)

theorem secondMoment_of_radius (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] levelRadius T s N t A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (B*B)) (secondMoment T s N t))
      (natCode (N*(s*(s*(A*A))))) :=
  secondMoment_of_bounds (levelBounds_of_radius hb (le_refl _) h)

theorem sampled_of_radius (eq : Γ ⊢[PRAAx] N ≐ J*I) (hb : Γ ⊢[PRAAx] le one B)
    (room : Γ ⊢[PRAAx] le (D*I*s*(A*A)) (B*B))
    (h : Γ ⊢[PRAAx] levelRadius T s N t A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (secondMoment T s N t)) (natCode (J*s)) := by
  refine rescale_upper (Common.one_le_mul _ _ hb hb) ?_ (secondMoment_of_radius hb h)
  ipra_rw [eq]
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (J*s) room)

/-- An integral precision for a requested saving of D². -/
def samplePrecision (D I s : PTm n) := D*succ (I*s)

ipra_subst samplePrecision

theorem sampled_of_precision (eq : Γ ⊢[PRAAx] N ≐ J*I) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] levelRadius T s N t one (samplePrecision D I s)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (D*D)) (secondMoment T s N t)) (natCode (J*s)) := by
  refine sampled_of_radius eq (Common.one_le_mul _ _ hd (Common.one_le_succ _)) ?_ h
  ipra_le!

#print axioms secondMoment_of_radius
#print axioms sampled_of_radius
#print axioms sampled_of_precision

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
