import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitSecondMoment

/-! # One finite sum suffices for the selector's second moment

The summand at g is the squared Hilbert–Schmidt norm of A* U_g A
in the original source metric. The group enumeration may have a kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode add_monotone)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalDivision (reciprocal)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_add
  matTrace_scale matTrace_mul_cyclic)
open RationalGreedySubspaceSelection (matAvg matSum matSum_zero matSum_succ subst_matSum subst_matAvg)


open RationalPermutationSum (permutes subst_permutes)
open RationalMatrixAverages (test subst_test test_reindex)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalGreedySubspaceSelection (translateEnergyBody greedy199Param subst_greedy199Param
  matTrace_mul_matAvg_le)
open RationalIndependentColumns (isometries subst_isometries isometry_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalMatrixAverages (testBody testData test_body_at test_avg_eq)
open RationalGreedySubspaceSelection (inst2_translateEnergyBody)
open RationalMetricTraceInequalities (rectMetricAdjoint hsNormSq)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open RationalArgmin (transitive)

def orbitTerm (U : PTm 2) := testBody (translateEnergyBody U)

def orbitData (G H A m s y : PTm n) :=
  testData (energy G H A m s) m (greedy199Param G H A m s y)

def orbitSum (U : PTm 2) (G H A N m s y : PTm n) :=
  RationalFiniteSum.sum (orbitTerm U) N (orbitData G H A m s y)

theorem orbit_term (U : PTm 2) (A y g : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let W := matMul (inst2 U g y) A m m s
    Γ ⊢[PRAAx] inst2 (orbitTerm U) g (orbitData G H A m s y) ≐
      hsNormSq H H (matMul (rectMetricAdjoint G H A m s) W s m s) s s := by
  intro W
  refine (test_body_at (translateEnergyBody U) _ _ _ g).eqTrans ?_
  exact (test_congr (matEq_refl _ m m) (matEq_of_eq (inst2_translateEnergyBody U g G H A m s y))).eqTrans
    (overlap_eq A W gs gp hs hp)

theorem orbit_bound (A : PTm n) {U p q : PTm 2} {G H N m s y w : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (h : Γ ⊢[PRAAx] leftAction U p q N m y w) :
    Γ ⊢[PRAAx] rationalLE (moment U G H A N m s y)
      (multiply (reciprocal (natCode N)) (orbitSum U G H A N m s y)) :=
  rationalLE_congr (.eqRefl _) (test_avg_eq (translateEnergyBody U) _ _ _ N)
    (moment_le_row A gs gp hs hp hN iso h)

def singleBound (U : PTm 2) (G H A N m s v b y : PTm n) :=
  rationalLE (multiply (natCode (v * pw b (num 4)))
    (multiply (reciprocal (natCode N)) (orbitSum U G H A N m s y)))
    (natCode ((pw b (num 4) + num 9) * s * s))

theorem second_of_single {U p q : PTm 2} {G H A N m s v b y w : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (h : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (sum : Γ ⊢[PRAAx] singleBound U G H A N m s v b y) :
    Γ ⊢[PRAAx] secondBound U G H A N m s v b y :=
  transitive (multiply_monotone _ _ _ (natCode_nonnegative _) (orbit_bound A gs gp hs hp hN iso h)) sum

#print axioms orbit_term
#print axioms second_of_single

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
