import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientGrid

/-! Interchange the interpolation grid and the retained fillings at one site.
Each row uses the same kernel and the same left minor at all grid points. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open MinorLift (gate subst_gate subst_spaced kernel subst_kernel)
open MinorSite (localLeft subst_localLeft polynomial subst_polynomial subst_degree)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry rowSumBody columnSumBody
  row_sum_at column_sum_at rowFirst columnFirst fubini)
open GaussianRationalFiniteSum (multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retainedData (W j X D s : PTm n) := pairT (pairT W j) (pairT X (pairT D s))
ipra_subst retainedData

def retainedTerm (W j X D s i : PTm n) :=
  qmul (localLeft X D s i) (MinorLift.spaced W j (MinorSite.polynomial D s i) (MinorSite.degree D s i))
ipra_subst retainedTerm

def retainedBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  retainedTerm (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 0)

theorem retained_body_at (W j X D s i : PTm n) :
    Γ ⊢[PRAAx] inst2 retainedBody i (retainedData W j X D s) ≐
      qmul (localLeft X D s i) (MinorLift.spaced W j (MinorSite.polynomial D s i) (MinorSite.degree D s i)) := by
  change Γ ⊢[PRAAx] _ ≐ retainedTerm W j X D s i
  simp only [inst2,retainedBody,retainedData,subst_retainedTerm,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT W j) (pairT X (pairT D s))
  have b := snd_pair (Γ := Γ) (pairT W j) (pairT X (pairT D s))
  ipra_congr (retainedTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [a.fstE,a.sndE,b.fstE,b.sndE.fstE,b.sndE.sndE,.eqRefl i] using [subst_retainedTerm]

def retainedCoefficient (W j X D s : PTm n) :=
  GaussianRationalFiniteSum.sum retainedBody (retainedSize D s) (retainedData W j X D s)
ipra_subst retainedCoefficient [GaussianRationalFiniteSum.subst_sum]

def stencil (W j U X D s i u : PTm n) :=
  qmul (localLeft X D s i) (MinorLift.term W j U (MinorSite.polynomial D s i) u)
ipra_subst stencil [MinorLift.subst_term]

def stencilBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  stencil (fstT a) (fstT (sndT a)) (sndT (sndT a))
    (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 0) (var 1)

theorem stencil_at (W j U X D s i u : PTm n) :
    Γ ⊢[PRAAx] inst3 stencilBody i u (interpolationData W j U X D s) ≐
      stencil W j U X D s i u := by
  simp only [inst3,stencilBody,interpolationData,subst_stencil,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have a := fst_pair (Γ := Γ) (pairT W (pairT j U)) (pairT X (pairT D s))
  have b := snd_pair (Γ := Γ) (pairT W (pairT j U)) (pairT X (pairT D s))
  ipra_congr (stencil (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [a.fstE,a.sndE.fstE,a.sndE.sndE,b.fstE,b.sndE.fstE,b.sndE.sndE,.eqRefl i,.eqRefl u]
    using [subst_stencil]

theorem stencil_exchange (W j U X D s i u : PTm n) :
    Γ ⊢[PRAAx] stencil W j U X D s i u ≐
      qmul (MinorLift.kernel W j U u) (qmul (localLeft X D s i) (evaluate (MinorSite.polynomial D s i) (gridPoint u))) :=
  (qmul_associative (localLeft X D s i) (MinorLift.kernel W j U u)
    (evaluate (MinorSite.polynomial D s i) (gridPoint u))).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

#print axioms retained_body_at
#print axioms stencil_at
#print axioms stencil_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
