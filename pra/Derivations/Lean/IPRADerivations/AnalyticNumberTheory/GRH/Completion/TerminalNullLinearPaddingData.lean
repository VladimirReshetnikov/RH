import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingActive

/-! Numerical arguments for the actual triangular sum. The site, row and
source component are fixed while the ordinal ranges below the height. -/

set_option autoImplicit false
set_option maxHeartbeats 1210000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul_canonical canonical canonical_congr subst_qzero)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot sum_delta_canonical delta_body_at)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def triangleData (Y G C N r b a y : PTm n) :=
  pairT (pairT (pairT Y G) (pairT C N)) (pairT (pairT r b) (pairT a y))
ipra_subst triangleData

def activeBody : PTm 2 :=
  let z := sndT (var 1)
  let u := fstT (fstT z)
  let v := sndT (fstT z)
  let w := fstT (sndT z)
  let t := sndT (sndT z)
  activeValue (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (fstT (var 1)) (var 0)
    (sndT w) (fstT t) (sndT t)

theorem active_body_at (Y G C N r h k b a y : PTm n) :
    Γ ⊢[PRAAx] inst2 activeBody k (pairT h (triangleData Y G C N r b a y)) ≐
      activeValue Y G C N r h k b a y := by
  have s := snd_pair (Γ := Γ) h (pairT (pairT (pairT Y G) (pairT C N)) (pairT (pairT r b) (pairT a y)))
  simp only [activeBody,triangleData,inst2,subst_activeValue,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (activeValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) : PTm 10)
    with [s.fstE.fstE.fstE,s.fstE.fstE.sndE,s.fstE.sndE.fstE,s.fstE.sndE.sndE,
      s.sndE.fstE.fstE,fst_pair h _,.eqRefl k,s.sndE.fstE.sndE,s.sndE.sndE.fstE,
      s.sndE.sndE.sndE] using [subst_activeValue]

def heightBody : PTm 2 :=
  GaussianRationalFiniteSum.sum activeBody (var 0) (pairT (var 0) (var 1))

theorem height_body_at (x h : PTm n) :
    Γ ⊢[PRAAx] inst2 heightBody h x ≐
      GaussianRationalFiniteSum.sum activeBody h (pairT h x) := by
  simp only [heightBody,inst2,GaussianRationalFiniteSum.subst_sum,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

#print axioms active_body_at
#print axioms height_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
