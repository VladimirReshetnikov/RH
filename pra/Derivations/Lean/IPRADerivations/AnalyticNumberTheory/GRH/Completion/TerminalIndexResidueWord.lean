import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueRing

/-! One summand of the determinant, including its actual permutation
sign, only depends on the residues of the selected entries. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)
open GaussianPolynomialDeterminantTerms (cell subst_cell stage stage_zero stage_succ stage_length
  subst_stage tableShape subst_tableShape factor_length sign_canonical term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (F m A B d k i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift k) ⟶
  reduce (Syn.shift F) (Syn.shift m) (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift d) ≐
  reduce (Syn.shift F) (Syn.shift m) (cell (Syn.shift B) (Syn.shift i) (var 0)) (Syn.shift d))

def matrix (F m A B d h k : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift h) ⟶
  row (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift B) (Syn.shift d) (Syn.shift k) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_reduce,subst_cell]
ipra_subst matrix [Syn.subst_shift,Syn.shift_subst,subst_row]

theorem get {F m A B d h k i j : PTm n} (e : Γ ⊢[PRAAx] matrix F m A B d h k)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] reduce F m (cell A i j) d ≐ reduce F m (cell B i j) d := by
  ipra_specialize e at i as r with [hi] using [matrix,subst_row]
  ipra_elim r at j with [hj] using [row,subst_reduce,subst_cell]

theorem congr {F m A B a b : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m B b := by
  ipra_congr (reduce (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl F,.eqRefl m,h,e] using [subst_reduce]

theorem stages (F m A B d k w j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] tableShape A k d) (hb : Γ ⊢[PRAAx] tableShape B k d)
    (e : Γ ⊢[PRAAx] matrix F m A B d k k) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] reduce F m (stage A k d w j) (j*d) ≐ reduce F m (stage B k d w j) (j*d) := by
  ipra_induct_upto j using [subst_reduce,subst_stage]
  · exact congr ((stage_zero _ _ _ _).eqTrans (stage_zero _ _ _ _).eqSymm) (.eqRefl _)
  · ipra_step [ih,hi] with [hm,ha,hb,e,hj] using [subst_reduce,subst_stage,subst_tableShape,subst_matrix]
    ipra_scope i sh Δ shifting [k,d,w]
    have hk := le_trans hi hj
    have v := get e (digit_bound k' w' i hk) hk
    have f : Δ ⊢[PRAAx] succ i*d' ≐ i*d'+d' := by ipra_ring
    refine (congr (stage_succ _ _ _ _ _) f).eqTrans (Prf.eqTrans ?_ (congr (stage_succ _ _ _ _ _) f).eqSymm)
    exact multiply hm (stage_length _ _ _ _ _) (factor_length _ _ _ _ _ ha hk)
      (stage_length _ _ _ _ _) (factor_length _ _ _ _ _ hb hk) ih v

theorem signed (F m A B d k w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] tableShape A k d) (hb : Γ ⊢[PRAAx] tableShape B k d)
    (e : Γ ⊢[PRAAx] matrix F m A B d k k) :
    Γ ⊢[PRAAx] reduce F m (term A k d w) (k*d) ≐ reduce F m (term B k d w) (k*d) :=
  scale hm (sign_canonical k w) (stage_length _ _ _ _ _) (stage_length _ _ _ _ _)
    (stages F m A B d k w k hm ha hb e (le_refl k))

#print axioms stages
#print axioms signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
