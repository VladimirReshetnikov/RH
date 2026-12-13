import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftEntries

/-! A summand of the product expansion separates into the product of the
interpolation weights and the product of polynomial values. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_zero product_succ)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_at (a b m u s : PTm n) :
    Γ ⊢[PRAAx] inst2 (choiceBody combinedBody) s (choiceData m u (pairT a b)) ≐
      qmul (inst2 (choiceBody scalarBody) s (choiceData m u a))
        (inst2 (choiceBody valueBody) s (choiceData m u b)) :=
  (choice_body_at _ _ _ _ _).eqTrans ((combined_at _ _ _ _).eqTrans
    (qmul_congr (choice_body_at _ _ _ _ _).eqSymm (choice_body_at _ _ _ _ _).eqSymm))

theorem split_choice (a b m u Q : PTm n) :
    Γ ⊢[PRAAx] choiceProduct combinedBody m Q u (pairT a b) ≐
      qmul (choiceProduct scalarBody m Q u a) (choiceProduct valueBody m Q u b) := by
  ipra_induct_upto Q using [subst_choiceProduct,subst_pairT,subst_qmul]
  · refine (product_zero _ _).eqTrans (Prf.eqTrans ?_
      (qmul_congr (product_zero _ _) (product_zero _ _)).eqSymm)
    exact (GaussianReciprocalHorner.qmul_one_right _
      GaussianRationalSyntheticDivision.qone_canonical).eqSymm
  · ipra_step [ih,_hs] using [subst_choiceProduct,subst_pairT,subst_qmul]
    refine (product_succ _ _ _).eqTrans ((qmul_congr ih (split_at _ _ _ _ _)).eqTrans ?_)
    refine Prf.eqTrans ?_ (qmul_congr (product_succ _ _ _) (product_succ _ _ _)).eqSymm
    exact (GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (.eqRefl _)).eqTrans
          (GaussianReciprocalHorner.qmul_associative _ _ _)))).eqTrans
            (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm)

#print axioms split_at
#print axioms split_choice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
