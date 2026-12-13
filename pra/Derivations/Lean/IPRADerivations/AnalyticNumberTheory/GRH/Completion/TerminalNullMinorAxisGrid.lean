import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSum

/-! Sample the original rectangular minor product with independent Kronecker parameters for the two axes. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open MinorSubst (powerSites subst_powerSites minorProd subst_minorProd wordCount subst_wordCount
  family subst_family)
open MinorSite (siteValues subst_siteValues)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (E b c Q N m S V r z w : PTm n) :=
  minorProd (powerSites b (gridPoint z) Q N m) (siteValues E c m Q (gridPoint w)) m S V r
ipra_subst point

def gridBody : PTm 3 :=
  let p := sndT (var 2)
  let a := fstT (fstT p)
  let u := sndT (fstT p)
  let t := fstT (sndT p)
  let v := sndT (sndT p)
  point (fstT (var 2)) (fstT a) (sndT a) (fstT u) (sndT u) (fstT t) (sndT t) (fstT v) (sndT v)
    (var 0) (var 1)

def grid (E b c Q N m S V r H K : PTm n) :=
  table gridBody (succ H) (succ K)
    (pairT E (pairT (pairT (pairT b c) (pairT Q N)) (pairT (pairT m S) (pairT V r))))
ipra_subst grid

theorem grid_at (E b c Q N m S V r H K z w : PTm n)
    (hz : Γ ⊢[PRAAx] lt z (succ H)) (hw : Γ ⊢[PRAAx] lt w (succ K)) :
    Γ ⊢[PRAAx] cell (grid E b c Q N m S V r H K) z w ≐ point E b c Q N m S V r z w := by
  let p := pairT (pairT b c) (pairT Q N)
  let q := pairT (pairT m S) (pairT V r)
  refine (table_lookup gridBody _ _ (pairT E (pairT p q)) _ _ hz hw).eqTrans ?_
  simp only [gridBody,subst_point,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have e := snd_pair (Γ := Γ) E (pairT p q)
  have a := e.fstE
  have d := e.sndE
  ipra_congr (point (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) : PTm 11)
    with [fst_pair E (pairT p q),a.fstE.fstE,a.fstE.sndE,a.sndE.fstE,a.sndE.sndE,d.fstE.fstE,
      d.fstE.sndE,d.sndE.fstE,d.sndE.sndE,.eqRefl z,.eqRefl w] using [subst_point]

#print axioms grid_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
