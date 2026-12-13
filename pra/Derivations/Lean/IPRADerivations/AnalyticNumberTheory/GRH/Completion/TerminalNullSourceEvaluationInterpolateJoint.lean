import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateData

/-! Combine the source evaluation with the coordinate kernel before interpolating a site. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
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

def observationBody : PTm 3 :=
  observation (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

theorem observation_at (X D s u : PTm n) :
    Γ ⊢[PRAAx] inst3 observationBody s u (pairT X D) ≐ observation X D s u := by
  ipra_eval [observationBody,subst_observation]

def jointBody : PTm 3 :=
  qmul (inst3 MinorLift.scalarBody (var 0) (var 1) (fstT (var 2)))
    (inst3 observationBody (var 0) (var 1) (sndT (var 2)))

theorem joint_at (a b s u : PTm n) :
    Γ ⊢[PRAAx] inst3 jointBody s u (pairT a b) ≐
      qmul (inst3 MinorLift.scalarBody s u a) (inst3 observationBody s u b) := by
  have e : inst3 jointBody s u (pairT a b) =
      qmul (inst3 MinorLift.scalarBody s u (fstT (pairT a b)))
        (inst3 observationBody s u (sndT (pairT a b))) := by
    unfold inst3
    simp only [jointBody,subst_qmul,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    rfl
  rw [e]
  exact qmul_congr (congrInst3 _ (.eqRefl _) (.eqRefl _) (fst_pair a b))
    (congrInst3 _ (.eqRefl _) (.eqRefl _) (snd_pair a b))

def rowData (p J c F w U X D : PTm n) :=
  pairT (MinorLift.left p J c F w U) (pairT X D)
ipra_subst rowData [MinorLift.subst_left]

theorem joint_row (p J c F w U X D s : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row jointBody s (succ U) (rowData p J c F w U X D) ≐
      interpolation (siteWeight p J c s) (digit F w s) U X D s := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody jointBody) _ _ _ _ ?_
  ipra_enter [_hu] using [subst_pairT,subst_rowData,subst_interpolationData,subst_siteWeight,subst_digit]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry jointBody _ _ _).eqTrans ((joint_at _ _ _ _).eqTrans ?_)
  exact (qmul_congr (MinorLift.scalar_at _ _ _ _ _ _ _ _) (observation_at _ _ _ _)).eqTrans
    (interpolation_body_at _ _ _ _ _ _ _).eqSymm

#print axioms observation_at
#print axioms joint_at
#print axioms joint_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
