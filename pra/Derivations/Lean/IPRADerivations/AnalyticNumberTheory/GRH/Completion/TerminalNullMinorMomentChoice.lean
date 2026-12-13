import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentData

/-! A tuple of selected grid entries evaluates precisely the encoded
monomial. Split the interpolation scalar off that evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tuple_body_at rowProduct expansion_total)
open MonomialValue (monomial subst_monomial digit_at digitBody)
open MinorLift (points subst_points point_at)
open GaussianRationalFiniteProduct (product_congr_bounded product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem values (m Q b e u : PTm n) :
    Γ ⊢[PRAAx] choiceProduct node m Q u (pairT b e) ≐ monomial (points m Q u) b Q e := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_choiceData,subst_pairT,subst_points]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  refine (choice_body_at _ _ _ _ _).eqTrans ((node_at _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (digit_at _ _ _ _).eqSymm
  exact congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) (point_at _ _ _ _ hs).eqSymm

theorem split_at (a z m u s : PTm n) :
    Γ ⊢[PRAAx] inst2 (choiceBody coupled) s (choiceData m u (pairT a z)) ≐
      qmul (inst2 (choiceBody MinorLift.scalarBody) s (choiceData m u a))
        (inst2 (choiceBody node) s (choiceData m u z)) :=
  (choice_body_at _ _ _ _ _).eqTrans ((coupled_at _ _ _ _).eqTrans
    (qmul_congr (choice_body_at _ _ _ _ _).eqSymm (choice_body_at _ _ _ _ _).eqSymm))

theorem split (a z m u Q : PTm n) :
    Γ ⊢[PRAAx] choiceProduct coupled m Q u (pairT a z) ≐
      qmul (choiceProduct MinorLift.scalarBody m Q u a) (choiceProduct node m Q u z) := by
  ipra_induct_upto Q using [subst_choiceProduct,subst_pairT,subst_qmul]
  · refine (product_zero _ _).eqTrans (Prf.eqTrans ?_
      (qmul_congr (product_zero _ _) (product_zero _ _)).eqSymm)
    exact (GaussianReciprocalHorner.qmul_one_right _
      GaussianRationalSyntheticDivision.qone_canonical).eqSymm
  · ipra_step [ih,_hs] using [subst_choiceProduct,subst_pairT,subst_qmul]
    refine (product_succ _ _ _).eqTrans ((qmul_congr ih (split_at _ _ _ _ _)).eqTrans ?_)
    exact (GaussianRationalPowerAlgebra.qmul_shuffle _ _ _ _).eqTrans
      (qmul_congr (product_succ _ _ _) (product_succ _ _ _)).eqSymm

#print axioms values
#print axioms split_at
#print axioms split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
