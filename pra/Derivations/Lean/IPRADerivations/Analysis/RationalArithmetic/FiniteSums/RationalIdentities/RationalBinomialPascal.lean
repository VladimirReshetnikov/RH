import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialTransform
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Core.LogicTactics

/-! # Pascal's rule for the rational binomial transform

The previous row has zero weight at the new final index. We can
therefore split the entire tail by Pascal's rule and restore the
first term of the previous row without a boundary case. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalBinomial

open_ipra
open GaussianRationalFiniteProduct (offset_at)
open RationalAlgebra (add_congr add_associative add_commutative multiply_congr
  multiply_commutative multiply_add)
open RationalArithmetic (add)
open RationalFiniteSum (sum)
open RationalKernel (sum_eq)
open RationalSumAdditivity (added_term sum_additive)
open RationalSumReversal (sum_first)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem next_at (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB f) i (pairT one x) ≐ inst2 f (succ i) x := by
  have index : Γ ⊢[PRAAx] one+i ≐ succ i := by ipra_ring
  exact (offset_at f one i x).eqTrans (congrInst2 f index (.eqRefl _))

private theorem tail_term (f : PTm 2) (m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (termBody f)) i (pairT one (pairT (succ m) x)) ≐
      add (inst2 (offB (termBody f)) i (pairT one (pairT m x)))
        (inst2 (termBody (offB f)) i (pairT m (pairT one x))) := by
  exact ipra_chain [
    next_at (termBody f) i (pairT (succ m) x),
    term_at f (succ m) x (succ i),
    multiply_congr (coeff_pascal m i) (.eqRefl _),
    multiply_commutative _ _,
    multiply_add _ _ _,
    add_congr (multiply_commutative _ _) (multiply_commutative _ _),
    add_congr (.eqRefl _) (multiply_congr (.eqRefl _) (next_at f i x).eqSymm),
    ← add_congr ((next_at (termBody f) i (pairT m x)).eqTrans (term_at f m x (succ i)))
      (term_at (offB f) m (pairT one x) i)]

private theorem split_tail (f : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] sum (offB (termBody f)) (succ m) (pairT one (pairT (succ m) x)) ≐
      add (sum (offB (termBody f)) (succ m) (pairT one (pairT m x)))
        (transform (offB f) m (pairT one x)) := by
  refine Prf.eqTrans ?_ (sum_additive (offB (termBody f)) (termBody (offB f)) (succ m)
    (pairT one (pairT m x)) (pairT m (pairT one x)))
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT]
  ipra_scope i _ _ shifting [m,x]
  exact (tail_term f m' x' i).eqTrans (added_term _ _ _ _ _).eqSymm

theorem transform_succ (f : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] transform f (succ m) x ≐
      add (transform f m x) (transform (offB f) m (pairT one x)) := by
  have first : Γ ⊢[PRAAx] inst2 (termBody f) zero (pairT (succ m) x) ≐
      inst2 (termBody f) zero (pairT m x) :=
    ipra_chain [term_at f (succ m) x zero,
      multiply_congr ((coeff_zero (succ m)).eqTrans (coeff_zero m).eqSymm) (.eqRefl _),
      ← term_at f m x zero]
  exact ipra_chain [
    sum_first (termBody f) (succ m) (pairT (succ m) x),
    add_congr first (split_tail f m x),
    ← add_associative _ _ _,
    add_congr (sum_first (termBody f) (succ m) (pairT m x)).eqSymm (.eqRefl _),
    add_congr (extend f x (le_succ_self m)) (.eqRefl _)]

/-- One transform of the adjacent sums computes the next transform of f. -/
theorem transform_pascal (f g : PTm 2) (m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐
        add (inst2 f (succ (var 0)) (Syn.shift x)) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] transform f (succ m) x ≐ transform g m y := by
  refine ipra_chain [transform_succ f m x, add_commutative _ _,
    ← sum_additive (termBody (offB f)) (termBody f) (succ m) (pairT m (pairT one x)) (pairT m x),
    ← sum_eq _ _ _ _ _ ?_]
  ipra_enter [hi] using [subst_pairT]
  ipra_scope i _ _ shifting [m,x,y]
  exact ipra_chain [
    term_at g m' y' i,
    multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi),
    multiply_add _ _ _,
    add_congr (multiply_congr (.eqRefl _) (next_at f i x').eqSymm) (.eqRefl _),
    ← add_congr (term_at (offB f) m' (pairT one x') i) (term_at f m' x' i),
    ← added_term _ _ _ _ _]

#print axioms transform_succ
#print axioms transform_pascal

end LeanProofs.IPRA.Analysis.RationalBinomial
