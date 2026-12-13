import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceAcross

/-! Every determinant in a charged filling has a natural factor,
the product of the charges of all selected rows, with multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open MinorSubst (evaluation subst_evaluation evaluation_at)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (C s V : PTm n) :=
  ap2 (prodF MinorSubst.weightBody) (sndT V) (pairT (entry C s) V)
ipra_subst cost

theorem det_across (p F S H w N s V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftDet p F S H (evaluation w (slotMatrix N s V) (sndT V)) (sndT V) ≐
      liftDet p F S H (across w N s V) (sndT V) := by
  apply lift_det_transpose p F S H _ _ _ hp hF
  unfold transposed transposedRow across
  ipra_enter [hj,hk] using [subst_cell,subst_transpose,subst_evaluation,subst_slotMatrix]
  exact (transpose_lookup _ _ _ _ _ hk hj).eqSymm

theorem column_across (p F S H w N T V d j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] column p F S H w (entry (slotFilling N T V d) j) ≐
      liftDet p F S H (across w N (entry T j) (entry V j)) (sndT (entry V j)) := by
  have e := slot_column N T V d j hj
  unfold column
  ipra_rw [e.fstE,e.sndE] using [subst_liftDet,subst_evaluation]
  exact det_across _ _ _ _ _ _ _ _ hp hF

theorem charged_column (p F S H C N Q w T V d j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (shape : Γ ⊢[PRAAx] slotLayout Q N T V d) (hj : Γ ⊢[PRAAx] lt j d) :
    let q := pw p (succ H)
    let t := entry (slotFilling N T V d) j
    Γ ⊢[PRAAx] scaledCoordinates q F (cost C (entry T j) (entry V j))
      (column p F S H w t) (column p F S H (charged q F C N Q w) t) := by
  dsimp only
  have slot := record_at Q N T V d j shape hj
  exact scale_rewrite _ _ _ _ _ _ _ _ (.eqRefl _)
    (column_across p F S H w N T V d j hp hF hj)
    (column_across p F S H (charged (pw p (succ H)) F C N Q w) N T V d j hp hF hj)
    (scale_det MinorSubst.weightBody p F S H _ _ _ _ hp hF
      (charged_across (pw p (succ H)) F C N Q w (entry T j) (entry V j) slot))

#print axioms det_across
#print axioms column_across
#print axioms charged_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
