import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateChoice

/-! The coordinate projection and the grid evaluation are the two finite sums of one matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalFubini (rowSumBody row_sum_at rowBody row_entry columnBody column_entry
  columnSumBody column_sum_at columnFirst rowFirst fubini subst_column subst_row)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open MinorLift (scalarBody scalar_at factorBody factor_at basis subst_basis
  fixedData subst_fixedData points subst_points point_at subst_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectionData (d X D m Q : PTm n) :=
  pairT d (pairT (pairT X D) (pairT m Q))
ipra_subst projectionData

def projectionGrid : PTm 3 :=
  let a := sndT (var 2)
  qmul (inst3 MinorLift.factorBody (var 0) (var 1) (fstT (var 2)))
    (choiceProduct observationBody (fstT (sndT a)) (sndT (sndT a)) (var 1) (fstT a))

theorem projection_entry (d X D m Q w u : PTm n) :
    Γ ⊢[PRAAx] inst3 projectionGrid w u (projectionData d X D m Q) ≐
      qmul (inst3 MinorLift.factorBody w u d) (choiceProduct observationBody m Q u (pairT X D)) := by
  let t := projectionData d X D m Q
  have e : inst3 projectionGrid w u t = qmul (inst3 MinorLift.factorBody w u (fstT t))
      (choiceProduct observationBody (fstT (sndT (sndT t))) (sndT (sndT (sndT t))) u
        (fstT (sndT t))) := by
    unfold inst3
    simp only [projectionGrid,subst_qmul,subst_inst3,subst_choiceProduct,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    rfl
  rw [e]
  have a := snd_pair (Γ := Γ) d (pairT (pairT X D) (pairT m Q))
  exact qmul_congr (congrInst3 _ (.eqRefl _) (.eqRefl _) (fst_pair _ _))
    (GaussianRationalTupleExpansion.choice_product_congr _ a.sndE.fstE a.sndE.sndE (.eqRefl _) a.fstE)

theorem projection_factor (p F S H Q A l J c U X D w u : PTm n) :
    Γ ⊢[PRAAx] inst3 projectionGrid w u (projectionData (MinorLift.fixedData p F S H Q A l J c U) X D (succ U) Q) ≐
      qmul (MinorLift.basis p F S H Q A l w)
        (choiceProduct jointBody (succ U) Q u (rowData p J c F w U X D)) := by
  refine (projection_entry _ _ _ _ _ _ _).eqTrans ?_
  refine (qmul_congr (MinorLift.factor_at _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (split_joint _ _ _ _ _).eqSymm)

theorem projection_row (p F S H Q A l J c U X D w : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowSumBody projectionGrid) w (pairT (pw (succ U) Q)
      (projectionData (MinorLift.fixedData p F S H Q A l J c U) X D (succ U) Q)) ≐
      qmul (MinorLift.basis p F S H Q A l w)
        (GaussianRationalTupleExpansion.tupleSum jointBody (succ U) Q (rowData p J c F w U X D)) := by
  refine (row_sum_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_multiply (GaussianRationalTupleExpansion.tupleBody jointBody)
    (MinorLift.basis p F S H Q A l w) (pw (succ U) Q)
    (GaussianRationalTupleExpansion.tupleData (succ U) Q (rowData p J c F w U X D)))
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody projectionGrid) _ _ _ _ ?_
  ipra_enter [_hu] using [subst_pairT,subst_projectionData,MinorLift.subst_fixedData,
    MinorLift.subst_basis,GaussianRationalTupleExpansion.subst_tupleData,subst_rowData]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((projection_factor _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (tuple_body_at _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

#print axioms projection_entry
#print axioms projection_factor
#print axioms projection_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
