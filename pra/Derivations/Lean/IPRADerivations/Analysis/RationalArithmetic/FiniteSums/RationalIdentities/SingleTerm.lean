import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! # A rational sum supported at one index

Only the selected term needs to be well formed. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.Analysis.RationalSumSingle

open_ipra
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalSumZero (add_zero_right sum_of_zero)
open RationalAlgebra (add_congr add_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def supportedAt (f : PTm 2) (N k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ scalarZero)
ipra_subst supportedAt [Syn.subst_shift,Syn.shift_subst,subst_scalarZero,subst_inst2]

theorem off_support (f : PTm 2) (N k x i : PTm n) (h : Γ ⊢[PRAAx] supportedAt f N k x)
    (hi : Γ ⊢[PRAAx] lt i N) (ne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] inst2 f i x ≐ scalarZero := by
  ipra_elim h at i with [hi,ne] using [supportedAt,subst_scalarZero,subst_inst2]

private theorem advance (f : PTm 2) (N k x i : PTm n) (h : Γ ⊢[PRAAx] supportedAt f N k x)
    (wf : Γ ⊢[PRAAx] wellFormed (inst2 f k x)) (hi : Γ ⊢[PRAAx] lt i N)
    (ih : Γ ⊢[PRAAx] lt k i ⟶ sum f i x ≐ inst2 f k x)
    (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] sum f (succ i) x ≐ inst2 f k x := by
  refine (RationalFiniteSum.sum_succ f i x).eqTrans ?_
  ipra_cases lt_or_le k i as [before,now] with [h,wf,hi,ih,hk]
  · exact (add_congr (.eqRefl _) (off_support f N k x i h hi (Order.ne_symm
      (Common.ne_of_lt before)))).eqTrans ((add_zero_right _ (sum_well_formed _ _ _)).eqTrans
        (ih.impE before))
  · have same := le_antisymm now (Order.le_of_lt_succ hk)
    refine (add_congr (sum_of_zero f i x ?_) (congrInst2 f same (.eqRefl x))).eqTrans
      ((add_commutative _ _).eqTrans (add_zero_right _ wf))
    ipra_enter [hj] with [h,hi,now] using [subst_supportedAt,subst_inst2,subst_scalarZero]
    exact off_support f _ _ _ _ h (lt_of_lt_of_le hj (le_of_lt hi))
      (Common.ne_of_lt (lt_of_lt_of_le hj now))

theorem sum_single (f : PTm 2) (N k x : PTm n) (hk : Γ ⊢[PRAAx] lt k N)
    (h : Γ ⊢[PRAAx] supportedAt f N k x) (wf : Γ ⊢[PRAAx] wellFormed (inst2 f k x)) :
    Γ ⊢[PRAAx] sum f N x ≐ inst2 f k x := by
  refine Prf.impE (φ := lt k N) ?_ hk
  ipra_induct_upto N using [subst_sum,subst_inst2]
  · exact .impI (lt_zero_absurd _ .hyp0)
  · ipra_step [ih,hi] with [h,wf] using [subst_sum,subst_inst2,subst_supportedAt,subst_wellFormed]
    exact .impI (advance f _ _ _ _ h.wk wf.wk hi.wk ih.wk .hyp0)

theorem sum_value (f : PTm 2) (N k x z : PTm n) (hk : Γ ⊢[PRAAx] lt k N)
    (h : Γ ⊢[PRAAx] supportedAt f N k x) (value : Γ ⊢[PRAAx] inst2 f k x ≐ z)
    (wf : Γ ⊢[PRAAx] wellFormed z) : Γ ⊢[PRAAx] sum f N x ≐ z := by
  refine (sum_single f N k x hk h ?_).eqTrans value
  ipra_rw [value] using [subst_wellFormed]
  exact wf

#print axioms sum_single
#print axioms sum_value

end LeanProofs.IPRA.Analysis.RationalSumSingle
