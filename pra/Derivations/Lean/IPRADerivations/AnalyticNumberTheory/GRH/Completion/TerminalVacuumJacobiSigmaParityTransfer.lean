import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityPrecision

/-! An explicit dyadic approximation of the product by a square sum of two parity terms at each cell, with the odd term transposed. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiSigmaParityRadius (margin width)
open TerminalVacuumJacobiSigmaParityBudget (cutoff extent subst_cutoff subst_extent)
open TerminalVacuumJacobiSigmaParityProgram (parameters subst_parameters)
open TerminalVacuumJacobiSigmaParityTranspose (rawSum subst_rawSum skew_sum)
open TerminalVacuumJacobiSigmaParityPrecision (stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleSum (p q N c e T : PTm n) (a b r s : ZT n) :=
  rawSum (cutoff T) (parameters p q N c e (cutoff T) (extent T) a b r s)
ipra_subst sampleSum [subst_rawSum,subst_parameters,subst_cutoff,subst_extent]

theorem accuracy (p q N c e T m : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hT : Γ ⊢[PRAAx] le (num 20) T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (fit : Γ ⊢[PRAAx] lt (margin N b s) T) (hm : Γ ⊢[PRAAx] le m T) :
    Γ ⊢[PRAAx] distanceBounded (qmul (window p q N c e (extent T) a b) (window p q N c e (extent T) r s))
        (sampleSum p q N c e T a b r s) one (unit m) := by
  have err := TerminalVacuumJacobiSigmaParityPrecision.accuracy p q N c e T m a b r s hN he scale hT late fit hm
  have h1 := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 20)) hT
  have hH : Γ ⊢[PRAAx] le one (extent T) := by unfold extent; ipra_le! with [h1]
  exact distance_congr (.eqRefl _) (skew_sum p q N c e _ _ a b r s hN hH err.andE₁) (.eqRefl _) (.eqRefl _) err.andE₂

def statement (p N c e m : PTm n) (a b r s : ZT n) :=
  let T := stage N m b s
  let q := T*T
  let H := extent T
  (le one N ⋏ le one e ⋏ le e c) ⟶
    distanceBounded (qmul (window p q N c e H a b) (window p q N c e H r s))
      (sampleSum p q N c e T a b r s) one (unit m)

theorem result (p N c e m : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] statement p N c e m a b r s := by
  let T := stage N m b s
  have big : Γ ⊢[PRAAx] le (num 20) T :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have fit : Γ ⊢[PRAAx] lt (margin N b s) T := by unfold T stage; ipra_le!
  have paid : Γ ⊢[PRAAx] le m T := le_add_left _ _
  refine .impI ?_
  have h : (le one N ⋏ le one e ⋏ le e c) :: Γ ⊢[PRAAx] le one N ⋏ le one e ⋏ le e c := Prf.hyp0
  exact accuracy p (T*T) N c e T m a b r s h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ big.wk
    (le_refl _) fit.wk paid.wk

theorem result_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 13
    (statement (var 0) (var 1) (var 2) (var 3) (var 4)
      ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩ ⟨var 11,var 12⟩) :=
  closeUniv 13 (result _ _ _ _ _ _ _ _ _)

#print axioms accuracy
#print axioms result
#print axioms result_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTransfer
