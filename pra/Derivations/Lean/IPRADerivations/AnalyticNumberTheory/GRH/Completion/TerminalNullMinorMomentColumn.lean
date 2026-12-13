import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentSquare

/-! Sum over coordinate words in a column first to recover the
actual moment. Finite sum interchange then gives the row-first formula. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFubini (columnBody column_entry columnSumBody column_sum_at columnFirst rowFirst)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (subst_choiceProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem column_at (d m Q b e F u : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSumBody square) u (pairT (pw F Q) (frame d m Q b e)) ≐
      inst2 termBody u (data d F Q m b e) := by
  refine (column_sum_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (term_at _ _ _ _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (values m Q b e u))
  refine Prf.eqTrans ?_ (qmul_commutative _ _)
  refine Prf.eqTrans ?_ (sum_multiply (columnBody MinorLift.factorBody) _ (pw F Q) (pairT u d))
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody square) _ _ _ _ ?_
  ipra_enter [_hw] using [subst_pairT,subst_choiceProduct,subst_frame]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((square_at _ _ _ _ _ _ _).eqTrans ?_)
  refine (qmul_commutative _ _).eqTrans ?_
  exact (qmul_congr (.eqRefl _) (column_entry _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

theorem transpose (d F Q m b e : PTm n) :
    Γ ⊢[PRAAx] rowFirst square (pw F Q) (pw m Q) (frame d m Q b e) ≐ moment d F Q m b e := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] using [subst_pairT,subst_data,subst_frame]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact column_at _ _ _ _ _ _ _

#print axioms column_at
#print axioms transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
