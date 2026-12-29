import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms

/-! # Grouping weights over a bounded range of tags

Only the inputs with tags below the cutoff contribute. Their weights
may be recoded and the omitted inputs may use any representation of zero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra
open GaussianRationalFubini (column_entry)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteFubini (column column_sum_at)
open RationalFiniteSum (sum sum_ext termwiseEq term)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSumZero (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag W V : PTm 2} {N K x y i b : PTm n}

def selectedTerm (j K a b : PTm n) :=
  (lt j K ⋏ rationalEq a b) ⋎ (le K j ⋏ rationalEq scalarZero b)

ipra_subst selectedTerm [subst_rationalEq,subst_scalarZero]

theorem send_column_outside (W : PTm 2) (h : Γ ⊢[PRAAx] le K (inst2 tag i x)) :
    Γ ⊢[PRAAx] column (sendTo tag W) i K x ≐ scalarZero := by
  refine sum_of_zero _ _ _ ?_
  ipra_enter [hj] with [h] using [subst_inst2,subst_pairT,subst_scalarZero]
  simpa only [GaussianRationalFubini.column_body_at] using
    (column_entry _ _ _ _).eqTrans (send_miss W (Common.ne_of_lt (lt_of_lt_of_le hj h)))

theorem selectedTerm.column (h : Γ ⊢[PRAAx] selectedTerm (inst2 tag i x) K (inst2 W i x) b) :
    Γ ⊢[PRAAx] rationalEq (column (sendTo tag W) i K x) b := by
  ipra_cases h as [inside,outside]
  · exact rationalEq_trans (send_column W inside.andE₁) inside.andE₂
  · exact rationalEq_trans (rationalEq_of_eq (send_column_outside W outside.andE₁)) outside.andE₂

theorem total_of_selection (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    selectedTerm (inst2 tag (var 0) (Syn.shift x)) (Syn.shift K)
      (inst2 W (var 0) (Syn.shift x)) (inst2 V (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] sum (grouped tag W) K (pairT N x) ≐ sum V N y := by
  refine (RationalFiniteFubini.fubini (sendTo tag W) K N x).eqTrans ?_
  apply sum_ext
  unfold termwiseEq term
  ipra_enter [hi] using [subst_rationalEq,subst_inst2,subst_pairT]
  exact rationalEq_trans (rationalEq_of_eq (column_sum_at _ _ _ _))
    (selectedTerm.column (h.allOpen.wk.impE hi))

#print axioms subst_selectedTerm
#print axioms send_column_outside
#print axioms selectedTerm.column
#print axioms total_of_selection

end LeanProofs.IPRA.Analysis.RationalFiberSum
