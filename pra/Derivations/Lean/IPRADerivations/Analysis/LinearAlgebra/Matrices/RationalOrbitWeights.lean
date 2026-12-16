import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSingleOrbitSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNaturalWeights

/-! # Exact natural weights for the full second moment of a matrix orbit -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalClearedSums (weights params cleared average_le)
open RationalFiniteSum (denominator denominator_positive)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalArgmin (rationalLE_congr)
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalMetricTraceInequalities (hsNormSq_nonneg)
open RationalMatrixAverages (subst_testData)
open RationalGreedySubspaceSelection (subst_greedy199Param)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst orbitData [subst_testData,subst_energy,subst_greedy199Param]

theorem orbit_nonnegative (U : PTm 2) (A N y : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] nonnegativeRows (orbitTerm U) N (orbitData G H A m s y) := by
  unfold nonnegativeRows
  ipra_enter [_hi] with [gs,gp,hs,hp] using [subst_symmetric,subst_positivePivots,
    subst_inst2,subst_orbitData]
  exact rationalLE_congr (.eqRefl _) (orbit_term U _ _ _ gs gp hs hp).eqSymm
    (hsNormSq_nonneg _ _ _ _ _ hs hp hs hp)

def weightData (U : PTm 2) (G H A N m s y : PTm n) :=
  params (orbitTerm U) N (orbitData G H A m s y)

def mainTerm (U : PTm 2) (G H A N m s y : PTm n) :=
  denominator (orbitTerm U) N (orbitData G H A m s y) * (N * (s*s))

theorem single_of_weights {U : PTm 2} {G H A N m s v b y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] le (pw b (num 4)*(v*ap2 (sumF (weights (orbitTerm U))) N (weightData U G H A N m s y)))
      ((pw b (num 4)+num 9)*mainTerm U G H A N m s y)) :
    Γ ⊢[PRAAx] singleBound U G H A N m s v b y := by
  have eq := cleared _ _ _ (orbit_nonnegative U A N y gs gp hs hp)
  apply average_le (denominator_positive _ _ _) hn eq
  unfold mainTerm weightData at h
  exact le_congr (by ipra_ring) (by ipra_ring) h

#print axioms single_of_weights

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
