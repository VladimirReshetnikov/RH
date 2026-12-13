import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateJoint

/-! Separate each coordinate product into kernel and observation factors and read the resulting grid tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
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
open GaussianRationalFiniteProduct (product_congr_bounded product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_site (a b m u s : PTm n) :
    Γ ⊢[PRAAx] inst2 (choiceBody jointBody) s (choiceData m u (pairT a b)) ≐
      qmul (inst2 (choiceBody MinorLift.scalarBody) s (choiceData m u a))
        (inst2 (choiceBody observationBody) s (choiceData m u b)) :=
  (choice_body_at _ _ _ _ _).eqTrans ((joint_at _ _ _ _).eqTrans
    (qmul_congr (choice_body_at _ _ _ _ _).eqSymm (choice_body_at _ _ _ _ _).eqSymm))

theorem split_joint (a b m u Q : PTm n) :
    Γ ⊢[PRAAx] choiceProduct jointBody m Q u (pairT a b) ≐
      qmul (choiceProduct MinorLift.scalarBody m Q u a) (choiceProduct observationBody m Q u b) := by
  ipra_induct_upto Q using [subst_choiceProduct,subst_pairT,subst_qmul]
  · refine (product_zero _ _).eqTrans (Prf.eqTrans ?_
      (qmul_congr (product_zero _ _) (product_zero _ _)).eqSymm)
    exact (GaussianReciprocalHorner.qmul_one_right _
      GaussianRationalSyntheticDivision.qone_canonical).eqSymm
  · ipra_step [ih,_hs] using [subst_choiceProduct,subst_pairT,subst_qmul]
    refine (product_succ _ _ _).eqTrans ((qmul_congr ih (split_site _ _ _ _ _)).eqTrans ?_)
    refine Prf.eqTrans ?_ (qmul_congr (product_succ _ _ _) (product_succ _ _ _)).eqSymm
    refine (qmul_associative _ _ _).eqTrans ?_
    exact (qmul_congr (.eqRefl _) (exchange _ _ _)).eqTrans (qmul_associative _ _ _).eqSymm

theorem site_values (X D m Q u : PTm n) :
    Γ ⊢[PRAAx] choiceProduct observationBody m Q u (pairT X D) ≐
      MinorSite.product X D (points m Q u) Q := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_choiceData,subst_pairT,subst_points,MinorSite.subst_programData]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  refine (choice_body_at _ _ _ _ _).eqTrans ((observation_at _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (MinorSite.value_body_at _ _ _ _).eqSymm
  unfold observation MinorSite.localValue
  ipra_scope s sh Δ shifting [m,u]
  ipra_rw [MinorLift.point_at m' _ u' s hs] using [MinorSite.subst_value]

#print axioms split_site
#print axioms split_joint
#print axioms site_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
