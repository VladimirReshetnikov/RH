import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLocal

/-! Present the same source specialization to the product and tuple-sum evaluators. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalFubini (row row_entry row_sum_at)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open TerminalFillingProductAction (fillingValid subst_fillingValid subst_compactActionData subst_retainedFillingCount)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalTupleExpansion (rowProduct tupleSum expansion_total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def programData (X D Z : PTm n) := pairT X (pairT D Z)
ipra_subst programData

def valueBody : PTm 2 :=
  let t := var 1
  localValue (fstT t) (fstT (sndT t)) (sndT (sndT t)) (var 0)

def termBody : PTm 3 :=
  let t := var 2
  localTerm (fstT t) (fstT (sndT t)) (sndT (sndT t)) (var 0) (var 1)

theorem value_body_at (X D Z s : PTm n) :
    Γ ⊢[PRAAx] inst2 valueBody s (programData X D Z) ≐ localValue X D Z s := by
  ipra_eval [valueBody,programData,subst_localValue]

theorem term_body_at (X D Z s i : PTm n) :
    Γ ⊢[PRAAx] inst3 termBody s i (programData X D Z) ≐ localTerm X D Z s i := by
  ipra_eval [termBody,programData,subst_localTerm]

theorem local_live_read (X D Z s i : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid (diagram D s) (count D s))
    (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    let F := action (entry X s) (diagram D s) (radix D s) (count D s) (entry Z s)
    Γ ⊢[PRAAx] inst2 MinorSubst.compactBody i (TerminalFillingProductAction.compactActionData F (count D s)) ≐
      inst2 (GaussianRationalFubini.rowBody termBody) i (pairT s (programData X D Z)) :=
  (summand _ _ _ _ _ _ hd hi).eqTrans ((row_entry _ _ _ _).eqTrans
    ((term_body_at _ _ _ _ _).eqTrans (local_live _ _ _ _ _ hi))).eqSymm

#print axioms value_body_at
#print axioms term_body_at
#print axioms local_live_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
