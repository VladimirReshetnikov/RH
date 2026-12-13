import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteShape

/-! Evaluate the original product of composed minors on each point of the source grid. -/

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

def value (X D b d z : PTm n) :=
  TerminalFillingProductAction.fillingProduct (action X D b d z) d
ipra_subst value [TerminalFillingProductAction.fillingProduct,GaussianRationalFiniteProduct.subst_qprod]

def gridBody : PTm 3 :=
  let t := var 2
  let s := fstT t
  let r := sndT t
  value (entry (fstT s) (var 0)) (sndT s) (fstT r) (sndT r) (gridPoint (var 1))

def grid (X D b d L H : PTm n) :=
  table gridBody L (succ H) (pairT (pairT X D) (pairT b d))
ipra_subst grid

theorem grid_at (X D b d L H i j : PTm n) (hi : Γ ⊢[PRAAx] lt i L)
    (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    Γ ⊢[PRAAx] cell (grid X D b d L H) i j ≐ value (entry X i) D b d (gridPoint j) := by
  refine (table_lookup gridBody _ _ _ _ _ hi hj).eqTrans ?_
  simp only [gridBody,subst_value,subst_entry,subst_fstT,subst_sndT,subst_gridPoint,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have p := fst_pair (Γ := Γ) (pairT X D) (pairT b d)
  have q := snd_pair (Γ := Γ) (pairT X D) (pairT b d)
  ipra_congr (value (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [entry_congr p.fstE (.eqRefl i),p.sndE,q.fstE,q.sndE,.eqRefl (gridPoint j)] using [subst_value]

#print axioms grid_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
