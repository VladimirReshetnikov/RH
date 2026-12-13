import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentSquare

/-! The row contribution is the basis coordinate multiplied by
the product of one-variable moments, with no exponent restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFubini (rowBody row_entry rowSumBody row_sum_at)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open MinorLift (basis subst_basis fixedData subst_fixedData left subst_left factor_at)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tuple_body_at rowProduct expansion_total)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem single (p F S H Q A l J c U b e w u : PTm n) :
    Γ ⊢[PRAAx] inst3 square w u (frame (fixedData p F S H Q A l J c U) (succ U) Q b e) ≐
      qmul (MinorLift.basis p F S H Q A l w)
        (choiceProduct coupled (succ U) Q u (pairT (left p J c F w U) (pairT b e))) := by
  refine (square_at _ _ _ _ _ _ _).eqTrans ?_
  refine (qmul_congr (MinorLift.factor_at _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (split _ _ _ _ _).eqSymm)

theorem row_at (p F S H Q A l J c U b e w : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowSumBody square) w (pairT (pw (succ U) Q)
      (frame (fixedData p F S H Q A l J c U) (succ U) Q b e)) ≐
      qmul (MinorLift.basis p F S H Q A l w)
        (rowProduct coupled (succ U) Q (pairT (left p J c F w U) (pairT b e))) := by
  refine (row_sum_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (expansion_total _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply (GaussianRationalTupleExpansion.tupleBody coupled)
    (MinorLift.basis p F S H Q A l w) (pw (succ U) Q)
    (GaussianRationalTupleExpansion.tupleData (succ U) Q (pairT (left p J c F w U) (pairT b e))))
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody square) _ _ _ _ ?_
  ipra_enter [_hu] using [subst_pairT,subst_frame,subst_fixedData,MinorLift.subst_basis,
    GaussianRationalTupleExpansion.subst_tupleData,subst_left]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((single _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (tuple_body_at _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

#print axioms single
#print axioms row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
