import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendRow

/-! A valid linear address forces a nonempty sample width. The
bounds therefore need no separate positivity assumption. -/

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
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_address (r H u : PTm n) (hu : Γ ⊢[PRAAx] lt u (r*H)) :
    Γ ⊢[PRAAx] lt (quo u H) r ⋏ lt (rem u H) H := by
  ipra_cases (zero_or_succ H) as [z,pos] with [hu]
  · exact lt_zero_absurd _ (lt_congr (.eqRefl _) (mul_eq_zero_of_right z) hu)
  exact .andI (Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hu))
    (rem_lt _ _ (Common.one_le_of_pos pos))

def flatRecords (W V T : PTm 2) (r H x : PTm n) :=
  recordRectangle (sampleMatrix W V T) r H x
ipra_subst flatRecords

theorem flat_at (W V T : PTm 2) (r H x u : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (r*H)) :
    let i := quo u H
    Γ ⊢[PRAAx] entry (flatRecords W V T r H x) u ≐
      samplePack (inst2 W i x) (inst2 V i x) (inst2 T i x) (rem u H) := by
  intro i
  rw [← sample_matrix_at]
  exact rectangle_record_at _ _ _ _ _ hu

#print axioms sample_address
#print axioms flat_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
