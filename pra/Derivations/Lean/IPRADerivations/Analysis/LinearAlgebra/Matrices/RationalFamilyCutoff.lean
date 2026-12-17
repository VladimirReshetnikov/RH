import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyWeights
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalClearedComparison
import IPRADerivations.Combinatorics.WeightedTests.UniformCutoff

/-! # A pointwise Hilbert–Schmidt bound for a selected family

The estimate at an output uses the rational squared norm before
the common denominator is computed. An upper bound on the number
of outputs pays for summing the selected errors. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total)
open LeanProofs.IPRA.Combinatorics.WeightedTests (uniform_cutoff selectedBound)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalClearedSums (rescale)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq)
open RationalOrthogonalBasis (le_of_natCode_le)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {Y L : PTm 2} {H s N x z D I B i : PTm n}

def pointwise (Y L : PTm 2) (H s N x z D I : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 L (var 0) (Syn.shift z) ≐ zero) ⟶
    rationalLE (multiply (natCode (Syn.shift D)) (hsNormSq (Syn.shift H) (Syn.shift H)
      (inst2 Y (var 0) (Syn.shift x)) (Syn.shift s) (Syn.shift s))) (natCode (Syn.shift I)))

ipra_subst pointwise [Syn.shift_subst,Syn.subst_shift,neg,subst_inst2,subst_rationalLE,
  subst_multiply,subst_natCode,subst_hsNormSq]

theorem cleared_point (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] lt i N)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq H H (inst2 Y i x) s s)) (natCode I)) :
    Γ ⊢[PRAAx] le (D*inst2 squares i (squareData Y H s N x)) (scaleOf Y H s N x*I) := by
  let Q := scaleOf Y H s N x
  have h := rescale D (one_mul Q).eqSymm (square_at Y x hs hp hi)
  ipra_rw [one_mul] at h using [subst_natCode]
  exact le_of_natCode_le (rationalLE_congr h (natCode_multiply Q I)
    (multiply_monotone _ _ _ (natCode_nonnegative Q) bound))

theorem family_cutoff (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hd : Γ ⊢[PRAAx] le one D) (count : Γ ⊢[PRAAx] le (B*N) D)
    (mask : Γ ⊢[PRAAx] Fm.all (le (inst2 L (var 0) (Syn.shift z)) one))
    (bound : Γ ⊢[PRAAx] pointwise Y L H s N x z D I) :
    Γ ⊢[PRAAx] le (B*total squares L N (squareData Y H s N x) z) (scaleOf Y H s N x*I) := by
  refine uniform_cutoff hd count mask ?_
  unfold selectedBound
  ipra_enter [hi,on] with [hs,hp] using [subst_symmetric,subst_positivePivots,neg,subst_inst2,
    subst_squareData,subst_scaleOf]
  exact cleared_point hs hp hi ((bound.allOpen.wk.wk.impE hi).impE on)

#print axioms cleared_point
#print axioms family_cutoff

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
