import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAligned
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendTemplate

/-! A rectangular power sum with an aligned template has exactly
the value of the shorter power sum over template slots. -/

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

def columnAgrees (f : PTm 3) (p R D r t j b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    agreesWith (Syn.shift p) (Syn.shift R) (Syn.shift D)
      (inst3 f (var 0) (Syn.shift j) (Syn.shift t)) (Syn.shift b))
ipra_subst columnAgrees [Syn.subst_shift,Syn.shift_subst]

def matrixAgrees (f : PTm 3) (p R D r H t B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    columnAgrees f (Syn.shift p) (Syn.shift R) (Syn.shift D) (Syn.shift r) (Syn.shift t)
      (var 0) (entry (Syn.shift B) (var 0)))
ipra_subst matrixAgrees [Syn.subst_shift,Syn.shift_subst]

theorem template_sum (f : PTm 3) (p R D r H t B : PTm n)
    (h : Γ ⊢[PRAAx] matrixAgrees f p R D r H t B) :
    Γ ⊢[PRAAx] powerSum p R D (recordRectangle f r H t) (r*H) ≐
      powerSum p R D (templateTable f B r H t) H := by
  refine (record_rectangle_sum _ _ _ _ _ _ _).eqTrans
    ((RationalFiniteFubini.fubini _ _ _ _).eqTrans ?_)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT,subst_powerData,subst_templateTable]
  ipra_scope j sh Δ shifting [p,R,D,r,H,t,B]
  refine (column_sum_at _ _ _ _).eqTrans ((aligned_column f p' R' D' r' t' j (entry B' j)
    (h.allOpen.wk.impE hj)).eqTrans (Prf.eqTrans ?_ (power_body_at _ _ _ _ _).eqSymm))
  ipra_rw [template_at f B' r' H' t' j hj] using [subst_powerTerm]
  exact (template_term _ _ _ _ _).eqSymm

#print axioms template_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
