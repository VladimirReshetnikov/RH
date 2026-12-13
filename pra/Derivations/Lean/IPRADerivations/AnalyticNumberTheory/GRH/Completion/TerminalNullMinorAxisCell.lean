import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisInputs

/-! A packed site carries the actual direction determinant product, its multiplicative factor, and the left action for the source expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSite (prefixDiagram subst_prefixDiagram prefix_selection prefix_shape_at prefixActions
  subst_prefixActions siteValues subst_siteValues)
open MinorSubst (fitsSource subst_fitsSource)
open TerminalFillingProductAction (fillingValid subst_fillingValid)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open MinorSubst (subst_assignment subst_factorProduct)
open MinorSite (direction_action subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteLayout (t D r : PTm n) :=
  slotLayout (qField t) (nField t) (sField t) (vField t) r ⋏
    D ≐ prefixDiagram (eField t) (mField t) (sField t) (vField t) r
ipra_subst siteLayout

def action (t r : PTm n) :=
  prefixActions (xField t) (mField t) (sField t) (vField t) r
ipra_subst action

def factor (t r : PTm n) :=
  MinorSubst.factorProduct (gField t) (cField t) (sField t) (vField t) r
ipra_subst factor [MinorSubst.subst_factorProduct]

def direction (t b z r : PTm n) :=
  let Y := siteValues (eField t) b (mField t) (qField t) z
  let X := MinorSubst.assignment (xField t) Y (gField t) (cField t) (mField t) (qField t) (nField t)
  MinorSubst.fillingValue X (slotFilling (nField t) (sField t) (vField t) r) r
ipra_subst direction [MinorSubst.subst_assignment,MinorSubst.subst_fillingValue]

theorem site_action (t D b z r : PTm n) (h : Γ ⊢[PRAAx] siteLayout t D r)
    (hd : Γ ⊢[PRAAx] fillingValid D r) :
    Γ ⊢[PRAAx] direction t b z r ≐
      qmul (factor t r) (MinorSite.value (action t r) D b r z) := by
  have small := fits_of_prefix _ _ _ _ _ _ h.andE₂ hd
  refine (direction_action _ _ _ _ _ _ _ _ _ _ _ _ h.andE₁ small).eqTrans ?_
  refine qmul_congr (.eqRefl _) ?_
  unfold action
  ipra_congr (MinorSite.value (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl (prefixActions (xField t) (mField t) (sField t) (vField t) r),
      h.andE₂.eqSymm,.eqRefl b,.eqRefl r,.eqRefl z] using [MinorSite.subst_value]

#print axioms site_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
