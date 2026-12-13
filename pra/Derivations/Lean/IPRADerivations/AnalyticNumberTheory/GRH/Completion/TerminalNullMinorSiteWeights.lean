import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLeft

/-! Compile rows of arbitrary left action matrices into their retained minor products. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount compactActionData subst_compactActionData)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarData subst_scalarData scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement equalRow agreement_at)
open GaussianTranslatedNonconstant (recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightBody : PTm 3 :=
  let t := var 2
  weight (entry (fstT t) (var 0)) (fstT (sndT t)) (sndT (sndT t)) (var 1)

def weights (X D d L : PTm n) :=
  table weightBody L (retainedFillingCount D d) (pairT X (pairT D d))
ipra_subst weights

theorem weight_at (X D d L i u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (weights X D d L) i u ≐ weight (entry X i) D d u := by
  refine (table_lookup weightBody _ _ _ _ _ hi hu).eqTrans ?_
  simp only [weightBody,subst_weight,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have e := snd_pair (Γ := Γ) X (pairT D d)
  ipra_congr (weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [entry_congr (fst_pair X (pairT D d)) (.eqRefl i),e.fstE,e.sndE,.eqRefl u] using [subst_weight]

#print axioms weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
