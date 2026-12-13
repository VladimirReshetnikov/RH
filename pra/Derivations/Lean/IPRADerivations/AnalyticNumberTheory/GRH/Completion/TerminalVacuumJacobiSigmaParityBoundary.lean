import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityMask
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRadial

/-! Each omitted product of the original Jacobi samples is uniformly small at the chosen radial clock. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBoundary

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst cell [TerminalVacuumJacobiSummand.subst_sample,subst_mode]
def clippedCell (left right : Bool) (p q N c e L j k : PTm n) (a b r s : ZT n) :=
  mask L (mode left N b j) (mode right N s k) (cell left right p q N c e j k a b r s)
ipra_subst clippedCell [subst_mask,subst_mode,subst_cell]

theorem excluded (left right : Bool) (N T L j k : PTm n) (b s : ZT n)
    (fit : Γ ⊢[PRAAx] le (radius N T b s) L)
    (h : Γ ⊢[PRAAx] neg (inBox L (mode left N b j) (mode right N s k))) :
    Γ ⊢[PRAAx] lt T j ⋎ lt T k := by
  refine .orE (lt_or_le T j) (.orI₁ Prf.hyp0) ?_
  refine .orE (lt_or_le T k) (.orI₂ Prf.hyp0) ?_
  exact .botE _ (.impE h.wk.wk (core left right N T L j k b s fit.wk.wk Prf.hyp1 Prf.hyp0))

theorem error (left right : Bool) (p q N c e T L j k : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hT : Γ ⊢[PRAAx] le one T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (fit : Γ ⊢[PRAAx] le (radius N T b s) L) :
    Γ ⊢[PRAAx] distanceBounded (cell left right p q N c e j k a b r s)
      (clippedCell left right p q N c e L j k a b r s) pairCap (unit (T*T)) := by
  let i := mode left N b j
  let t := mode right N s k
  let v := cell left right p q N c e j k a b r s
  refine .orE (zero_or_succ (excess L i t)) ?_ ?_
  · exact distance_congr (.eqRefl _) (keep _ _ _ v (fits_of_zero _ _ _ Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _) (distance_refl (unit_positive _))
  · ipra_branch off with [hN,he,scale,hT,late,fit]
    have bad : (excess L i t ≐ succ (pred (excess L i t))) :: Γ ⊢[PRAAx] neg (inBox L i t) := by
      refine .impI ?_
      have eq := off.wk.eqSymm.eqTrans (TerminalVacuumJacobiSigmaParityMask.fits L i t Prf.hyp0)
      exact lt_irrefl zero _ (le_congr (.eqRefl _) eq (zero_lt_succ _))
    have out := excluded left right N T L j k b s fit bad
    have small := product_decay left right p q N c e T j k a b r s hN he scale hT late out
    exact distance_congr (.eqRefl _) (remove_term L i t v off).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_zero_of_bounded (unit_positive _) small)

#print axioms excluded
#print axioms error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBoundary
