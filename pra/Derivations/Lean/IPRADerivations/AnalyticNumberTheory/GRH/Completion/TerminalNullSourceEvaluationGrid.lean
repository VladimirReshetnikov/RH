import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftColumn

/-! The same interpolation factor is used for every retained word. Keep it inside the sum until all grid points have been combined. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (row column rowBody rowSumBody columnBody columnSumBody row_entry
  column_entry row_sum_at column_sum_at columnFirst rowFirst fubini)
open GaussianRationalFiniteSum (sum sum_multiply multiply_body_at)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open MinorLift (weight subst_weight points subst_points square fullData subst_fullData)
open MinorSite (wordValue subst_wordValue sumTerm subst_sumTerm)
open MinorSource (words subst_words)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameters (X D Q d F m : PTm n) :=
  pairT (pairT X (pairT D Q)) (pairT d (pairT F m))
ipra_subst parameters

def nodeValue (d X D F m Q v u : PTm n) :=
  qmul (MinorLift.weight d F Q u) (sumTerm X D (points m Q u) Q v)
ipra_subst nodeValue

def grid : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  nodeValue (fstT b) (fstT a) (fstT (sndT a)) (fstT (sndT b)) (sndT (sndT b))
    (sndT (sndT a)) (var 0) (var 1)

theorem grid_at (X D Q d F m v u : PTm n) :
    Γ ⊢[PRAAx] inst3 grid v u (parameters X D Q d F m) ≐
      nodeValue d X D F m Q v u := by
  simp only [inst3,grid,parameters,subst_nodeValue,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  have a := fst_pair (Γ := Γ) (pairT X (pairT D Q)) (pairT d (pairT F m))
  have b := snd_pair (Γ := Γ) (pairT X (pairT D Q)) (pairT d (pairT F m))
  ipra_congr (nodeValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [b.fstE,a.fstE,a.sndE.fstE,b.sndE.fstE,b.sndE.sndE,a.sndE.sndE,.eqRefl v,.eqRefl u]
    using [subst_nodeValue]

theorem column_value (X D Q d F m u : PTm n) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    Γ ⊢[PRAAx] column grid u (words D Q) (parameters X D Q d F m) ≐
      qmul (MinorLift.weight d F Q u) (MinorSite.product X D (points m Q u) Q) := by
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (MinorSite.product_eq_sum X D (points m Q u) Q ok).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply MinorSite.sumBody (MinorLift.weight d F Q u) (words D Q)
    (MinorSite.sumData X D (points m Q u) Q))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hv] using [subst_parameters,subst_words,subst_pairT,MinorLift.subst_weight,subst_points,
    MinorSite.subst_sumData]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry grid _ _ _).eqTrans ((grid_at _ _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (multiply_body_at MinorSite.sumBody _ _ _).eqSymm
  exact qmul_congr (.eqRefl _) (MinorSite.sum_body_at _ _ _ _ _).eqSymm

#print axioms grid_at
#print axioms column_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
