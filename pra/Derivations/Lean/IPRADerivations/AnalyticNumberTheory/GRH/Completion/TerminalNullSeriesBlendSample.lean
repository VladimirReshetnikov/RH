import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendRecord

/-! Scale each supplied record and pad shorter lists with empty
records. Padding has zero value and creates no replay obligations. -/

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

def sampleScalar (w V j : PTm n) := multiply w (powerScalar (entry V j))
ipra_subst sampleScalar

def samplePack (w V t j : PTm n) :=
  select (Signum.sg (monus t j)) emptyPack (reweight (entry V j) (sampleScalar w V j))
ipra_subst samplePack [Signum.sg]

theorem sample_live (w V t j : PTm n) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] samplePack w V t j ≐ reweight (entry V j) (sampleScalar w V j) :=
  select_one _ _ _ (Totatives.sg_lt hj)

theorem sample_inactive (w V t j : PTm n) (hj : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] samplePack w V t j ≐ emptyPack :=
  select_zero _ _ _ (Totatives.sg_le hj)

theorem sample_term (p R D w V t j : PTm n) :
    Γ ⊢[PRAAx] powerTerm p R D (samplePack w V t j) ≐
      keepPath j t (multiply w (powerTerm p R D (entry V j))) := by
  ipra_cases (lt_or_le j t) as [live,late]
  · ipra_rw [sample_live w V t j live] using [subst_powerTerm]
    exact (reweight_term _ _ _ _ _).eqTrans ((multiply_associative _ _ _).eqTrans
      (select_one _ _ _ (Totatives.sg_lt live)).eqSymm)
  ipra_rw [sample_inactive w V t j late] using [subst_powerTerm]
  exact (empty_pack_term _ _ _).eqTrans (select_zero _ _ _ (Totatives.sg_le late)).eqSymm

def sampleMatrix (W V T : PTm 2) : PTm 3 :=
  let i := var 0
  let x := var 2
  samplePack (inst2 W i x) (inst2 V i x) (inst2 T i x) (var 1)

theorem sample_matrix_at (W V T : PTm 2) (i j x : PTm n) :
    inst3 (sampleMatrix W V T) i j x =
      samplePack (inst2 W i x) (inst2 V i x) (inst2 T i x) j := by
  simp only [sampleMatrix,inst3,subst_samplePack,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

#print axioms sample_live
#print axioms sample_inactive
#print axioms sample_term
#print axioms sample_matrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
