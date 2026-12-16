import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedFirstMoment

/-! # Greedy selection with the Gram estimate on the original map

The estimate at the identity concerns the projected map P A Q.
The Gram error and averaged second moment concern A itself.
Neither projection has to preserve the rank of A. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra

open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalArgmin (rationalLE rationalEq transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalDivision (subtract)
open RationalMatrixAlgebra (matMul)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMetricTraceInequalities (orthProjector hsNormSq)
open RationalIndependentColumns (isometries)
open RationalGreedySubspaceSelection (greedy199Param translateBlockBody greedyRank
  greedy_199_200_subspace_selection_of_budget)
open RootFreeGreedyRank (greedyStepCount199 logEnough199)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retainedEnergy (G H W m s a b : PTm n) :=
  rationalLE (subtract (natCode (pw b (num 4) * a)) (natCode (num 5 * s)))
    (multiply (natCode (pw b (num 4))) (hsNormSq G H W m s))

def secondBound (U : PTm 2) (G H A N m s v b y : PTm n) :=
  rationalLE (multiply (natCode (v * pw b (num 4))) (moment U G H A N m s y))
    (natCode ((pw b (num 4) + num 9) * s * s))

theorem projected_selection (U : PTm 2) (G H P Q A N m s v a b K logB logDen y : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (tr : Γ ⊢[PRAAx] rationalEq (matTrace P m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (comm : Γ ⊢[PRAAx] preserves U P N m y)
    (hb : Γ ⊢[PRAAx] le (num 1000) b) (hv : Γ ⊢[PRAAx] le one v)
    (ha : Γ ⊢[PRAAx] le one a) (size : Γ ⊢[PRAAx] le a s)
    (loss : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a))
    (kpos : Γ ⊢[PRAAx] le one K) (kbound : Γ ⊢[PRAAx] le K (pw b two))
    (hd : Γ ⊢[PRAAx] le one logDen) (rate : Γ ⊢[PRAAx] le (num 199 * a) (num 200 * v))
    (log : Γ ⊢[PRAAx] logEnough199 K logB logDen)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (first : Γ ⊢[PRAAx] retainedEnergy G H (matMul P (matMul A Q m s s) m m s) m s a b)
    (second : Γ ⊢[PRAAx] secondBound U G H A N m s v b y) :
    let W := matMul P (matMul A Q m s s) m m s
    let z := greedy199Param G H W m s y
    let j := greedyStepCount199 v a logB logDen
    Γ ⊢[PRAAx] le (monus K one * v) (K * greedyRank (translateBlockBody U) G N m s z j) ⋏
      le (num 199 * j * a * logDen) (num 240 * v * logB) := by
  intro W z j
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans (OrderTactics.one_le_num (by decide)) hb
  have bound := projected_budget gs gp hs hp pr hq hb1 near
  have sub := projected_inside U (matMul A Q m s s) s pr comm
  exact greedy_199_200_subspace_selection_of_budget U G H P W N m s v a b K logB logDen y
    gs gp hs hp pr tr hN iso sub bound hb hv (le_trans ha size) ha size loss kpos kbound hd rate log
    (transitive (multiply_monotone _ _ _ (natCode_nonnegative _)
      (projected_moment U A gs gp hs hp pr hq hN comm)) second)
    (transitive first (multiply_monotone _ _ _ (natCode_nonnegative _) (first_bound U H W s hN iso)))

#print axioms projected_selection

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
