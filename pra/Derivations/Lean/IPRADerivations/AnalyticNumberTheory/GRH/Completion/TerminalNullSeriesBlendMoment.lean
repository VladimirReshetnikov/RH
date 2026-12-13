import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAlign

/-! Each combined scalar is the ordinary interpolation functional
applied to the zero-padded column of sample scalars. -/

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
open TerminalJetExponential (add_zero_right multiply_zero_left multiply_zero_right)
open RationalAlgebra (add_congr add_commutative)
open RationalFiniteSum (sum_well_formed)
open GaussianRationalFubini (row_body_at row_entry column_body_at column_entry)
open RationalFiniteFubini (rowFirst row_sum_at columnFirst column_sum_at)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotScalarMatrix (V T : PTm 2) : PTm 3 :=
  let i := var 0
  let j := var 1
  let t := var 2
  keepPath j (inst2 T i t) (powerScalar (entry (inst2 V i t) j))

theorem sample_slot_scalar_at (V T : PTm 2) (i j t : PTm n) :
    inst3 (slotScalarMatrix V T) i j t =
      keepPath j (inst2 T i t) (powerScalar (entry (inst2 V i t) j)) := by
  simp only [slotScalarMatrix,inst3,subst_keepPath,subst_inst2,subst_powerScalar,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem sample_scalar (w V t j : PTm n) :
    Γ ⊢[PRAAx] powerScalar (samplePack w V t j) ≐
      multiply w (keepPath j t (powerScalar (entry V j))) := by
  ipra_cases (lt_or_le j t) as [live,late]
  · exact (reweight_scalar _ _ _ (sample_live w V t j live)).eqTrans
      (multiply_congr (.eqRefl w) (select_one _ _ _ (Totatives.sg_lt live)).eqSymm)
  ipra_rw [sample_inactive w V t j late] using [subst_powerScalar]
  exact (pack_scalar _ _ _ _ _ _).eqTrans ((multiply_congr (.eqRefl w)
    (select_zero _ _ _ (Totatives.sg_le late))).eqTrans (multiply_zero_right _)).eqSymm

theorem column_moment (W V T : PTm 2) (r t j : PTm n) :
    Γ ⊢[PRAAx] columnScalar (sampleMatrix W V T) r t j ≐
      RationalFiniteFubini.column (TerminalJetChain.first W (slotScalarMatrix V T)) j r t := by
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT]
  rw [← column_body_at,← column_body_at]
  refine (column_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  rw [scalar_matrix_at,sample_matrix_at,TerminalJetChain.first_at,sample_slot_scalar_at]
  exact sample_scalar _ _ _ _

#print axioms sample_slot_scalar_at
#print axioms sample_scalar
#print axioms column_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
