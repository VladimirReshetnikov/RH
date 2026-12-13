import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityBoundary

/-! Combine all four products of forward and backward Jacobi modes in the parity cutoff error. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityDirections

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul qadd qzero)
open MetricTactics (distance_refl distance_zero_of_bounded)
open TerminalVacuumJacobiIndex (mode subst_mode paired subst_paired)
open TerminalVacuumJacobiSigmaParityMask (mask subst_mask excess remove_term keep fits_of_zero)
open TerminalVacuumJacobiSigmaParityRadius (radius subst_radius width subst_width core inBox)
open TerminalVacuumJacobiSigmaParityRadial (cell product_decay pairCap subst_pairCap)
open TerminalVacuumJacobiSigmaParityBoundary (clippedCell subst_clippedCell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorCap : PTm n := (pairCap+pairCap)+(pairCap+pairCap)
ipra_subst errorCap [subst_pairCap]

def screened (p q N c e L j k : PTm n) (a b r s : ZT n) :=
  let term := fun u v => clippedCell u v p q N c e L j k a b r s
  qadd (qadd (term false false) (term false true)) (qadd (term true false) (term true true))
ipra_subst screened [subst_clippedCell]

private theorem expand (x y v w : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd x y) (qadd v w) ≐
      qadd (qadd (qmul x v) (qmul x w)) (qadd (qmul y v) (qmul y w)) := by
  ipra_gauss_eq

theorem error (p q N c e T L j k : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hT : Γ ⊢[PRAAx] le one T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (fit : Γ ⊢[PRAAx] le (radius N T b s) L) :
    Γ ⊢[PRAAx] distanceBounded (qmul (paired p q N c e a b j) (paired p q N c e r s k))
      (screened p q N c e L j k a b r s) errorCap (unit (T*T)) := by
  have term (u v : Bool) := TerminalVacuumJacobiSigmaParityBoundary.error
    u v p q N c e T L j k a b r s hN he scale hT late fit
  have pair (u : Bool) := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _
    (unit_positive _) (term u false) (term u true)
  have all := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _
    (unit_positive _) (pair false) (pair true)
  exact distance_congr (expand _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) all

#print axioms error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityDirections
