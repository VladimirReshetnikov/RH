import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitApproximation

/-! # Two approximation tests at the maximizing assignment -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalClearedSums (weights)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalIndependentColumns (isometries)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier small empty finish)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerChoice (choice)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorBudget (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def approximationCases (U B f rank scalar closed : PTm 2) (G H A N m s v b y I k z u r : PTm n) :=
  let w := weights (orbitTerm U)
  let x := weightData U G H A N m s y
  let i := choice w f rank I N (scale b k) x z
  let P := multiplier rank b k z i v
  (le (num 4*P*total f scalar N (pairT i z) u) (N*s) ⋏
    approximation U B f (remainder scalar) G H A N m s y r (pairT i z) u P b (num 8) one) ⋎
  (approximation U B f (remainder closed) G H A N m s y r (pairT i z) u P b (pw b (num 4)) (pw b (num 4)+one) ⋏
    small w f closed N b x z i u)

theorem single_of_approximation {U B f rank scalar closed : PTm 2}
    {G H A N m s v b y I k z u r : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hn : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (base : Γ ⊢[PRAAx] empty f N z)
    (cases : Γ ⊢[PRAAx] approximationCases U B f rank scalar closed G H A N m s v b y I k z u r) :
    Γ ⊢[PRAAx] singleBound U G H A N m s v b y := by
  let w := weights (orbitTerm U)
  let x := weightData U G H A N m s y
  let i := choice w f rank I N (scale b k) x z
  have h2 : Γ ⊢[PRAAx] le two b := by ipra_le! with [hb]
  refine single_of_weights gs gp hs hp hn ?_
  refine finish w f rank closed I N b k x z i u v _ hb base (.eqRefl _) ?_
  unfold approximationCases at cases
  ipra_rcases cases as ⟨size,test⟩ | ⟨test,rest⟩ with [gs,gp,hs,hp,iso,hb,near,h2]
  · exact .orI₁ (terminal_of_approximation gs gp hs hp iso hb near size test)
  · exact .orI₂ (.andI (opened_of_approximation gs gp hs hp h2 test) rest)

#print axioms single_of_approximation

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
