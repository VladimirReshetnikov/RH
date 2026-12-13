import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendRectangle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendSample

/-! The row sum is the sample value multiplied by its weight, with
no restriction on the denominator of that weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
open RationalFiniteFubini (rowFirst row_sum_at)
open GaussianRationalFubini (row_body_at row_entry)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem padded_power_row (W V T : PTm 2) (p R D H x i : PTm n)
    (ht : Γ ⊢[PRAAx] le (inst2 T i x) H) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (termMatrix (sampleMatrix W V T)) i H (powerData p R D x) ≐
      multiply (inst2 W i x) (powerSum p R D (inst2 V i x) (inst2 T i x)) := by
  refine Prf.eqTrans ?_ (sum_homogeneous powerBody (inst2 T i x) (inst2 W i x)
    (powerData p R D (inst2 V i x)))
  refine Prf.eqTrans ?_ (padded_body_sum (scaledBody powerBody) _ _ _ ht)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_powerData,subst_inst2]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((term_matrix_at _ _ _ _ _ _ _).eqTrans ?_)
  rw [sample_matrix_at]
  refine (sample_term _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (padded_body_at _ _ _ _).eqSymm)
  ipra_scope j sh Δ shifting [p,R,D,x,i]
  have e := (scaled_term powerBody j (inst2 W i' x') (powerData p' R' D' (inst2 V i' x')) (Γ := Δ)).eqTrans
    (multiply_congr (.eqRefl _) (power_body_at _ _ _ _ _))
  unfold RationalFiniteSum.term at e
  ipra_rw [e] using [subst_keepPath]

#print axioms padded_power_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
