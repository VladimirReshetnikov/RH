import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPeak
import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerCardinality

/-! # Counting and the full orbit estimate

Compare the weighted score at its computed maximizer. A small
selected set needs only a cardinality bound. Otherwise charge
the closed complement and estimate the open portion separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalClearedSums (weights params subst_params)
open RationalFiniteSum (denominator subst_denominator)
open RationalIndependentColumns (isometries subst_isometries isometry_at)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open LeanProofs.IPRA.Combinatorics.WeightedTests (capped terminal_of_count)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore
  (empty terminal opened small multiplier finish)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerChoice (choice)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorBudget (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weights_capped {U : PTm 2} {G H A N m s b y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b) :
    Γ ⊢[PRAAx] capped (weights (orbitTerm U)) N (weightData U G H A N m s y)
      (denominator (orbitTerm U) N (orbitData G H A m s y)*(two*s)) := by
  unfold capped weightData
  ipra_enter [hi] with [gs,gp,hs,hp,iso,hb,near] using [subst_symmetric,subst_positivePivots,
    subst_isometries,subst_nearIdentity,subst_gramOp,subst_denominator,subst_orbitData,subst_params,subst_inst2]
  exact weight_peak U _ gs gp hs hp hi (isometry_at iso hi) hb near

def countingCases (U f rank closed : PTm 2) (G H A N m s v b y I k z u : PTm n) :=
  let w := weights (orbitTerm U)
  let x := weightData U G H A N m s y
  let i := choice w f rank I N (scale b k) x z
  le (two*multiplier rank b k z i v*ap2 (sumF f) N (pairT i z)) (N*s) ⋎
    (opened w f rank closed N b k x z i u v (mainTerm U G H A N m s y) ⋏
      small w f closed N b x z i u)

theorem single_of_counting {U f rank closed : PTm 2} {G H A N m s v b y I k z u : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hn : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (base : Γ ⊢[PRAAx] empty f N z)
    (cases : Γ ⊢[PRAAx] countingCases U f rank closed G H A N m s v b y I k z u) :
    Γ ⊢[PRAAx] singleBound U G H A N m s v b y := by
  let w := weights (orbitTerm U)
  let x := weightData U G H A N m s y
  let i := choice w f rank I N (scale b k) x z
  have cap := weights_capped gs gp hs hp iso hb near
  refine single_of_weights gs gp hs hp hn ?_
  refine finish w f rank closed I N b k x z i u v _ hb base (.eqRefl _) ?_
  unfold countingCases at cases
  refine cases.orE (.orI₁ ?_) (.orI₂ .hyp0)
  apply terminal_of_count f rank cap.wk
  unfold mainTerm
  apply le_congr _ _ (mul_le_mul_left (denominator (orbitTerm U) N (orbitData G H A m s y)*s) Prf.hyp0) <;> ipra_ring

#print axioms single_of_counting

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
