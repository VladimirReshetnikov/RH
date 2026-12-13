import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteMatch

/-! A Gaussian sum of retained weights and source polynomial values. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorSubst (wordCount subst_wordCount fitsSource subst_fitsSource pairedData subst_pairedData
  minorProd minor_prod_eq_sum fillingValue assignment factorProduct column_det_product_subst)
open MinorSite (prefixDiagram subst_prefixDiagram prefixActions subst_prefixActions
  siteValues subst_siteValues weight subst_weight prefix_summand)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def term (A D b z r i : PTm n) :=
  qmul (MinorSite.weight A D r i) (evaluate (fillingPolynomial (entry (increasingPolynomials D r) i) b r) z)
ipra_subst term [MinorSite.subst_weight]

def parameters (A D b z r : PTm n) := pairT (pairT A D) (pairT (pairT b z) r)
ipra_subst parameters

def termBody : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT (sndT (var 1))
  term (fstT a) (sndT a) (fstT p) (sndT p) (sndT (sndT (var 1))) (var 0)

def sum (A D b z r R : PTm n) :=
  GaussianRationalFiniteSum.sum termBody R (parameters A D b z r)
ipra_subst sum [GaussianRationalFiniteSum.subst_sum]

theorem term_at (A D b z r i : PTm n) :
    Γ ⊢[PRAAx] inst2 termBody i (parameters A D b z r) ≐ term A D b z r i := by
  simp only [inst2,termBody,parameters,subst_term,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT A D) (pairT (pairT b z) r)
  have c := snd_pair (Γ := Γ) (pairT A D) (pairT (pairT b z) r)
  ipra_congr (term (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [a.fstE,a.sndE,c.fstE.fstE,c.fstE.sndE,c.sndE,.eqRefl i] using [subst_term]

#print axioms term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
