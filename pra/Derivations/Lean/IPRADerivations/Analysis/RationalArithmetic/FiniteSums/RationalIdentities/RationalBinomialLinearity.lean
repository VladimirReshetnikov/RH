import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialTransform
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Core.LogicTactics

/-! # Linearity of the rational binomial transform

The input rows may be arbitrary rational codes. When all earlier
terms vanish, the transform normalizes the last code. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalBinomial

open_ipra
open RationalAlgebra (add_congr add_commutative multiply_add multiply_congr
  multiply_associative multiply_commutative)
open RationalArithmetic (add multiply multiply_guard recode)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalKernel (sum_eq)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalSumAdditivity (sum_additive added_term)
open RationalSumLinearity (sum_homogeneous scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transform_add (f g h : PTm 2) (m x y z : PTm n)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        add (inst2 g (var 0) (Syn.shift y)) (inst2 h (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] transform f m x ≐ add (transform g m y) (transform h m z) := by
  refine Prf.eqTrans (sum_eq _ _ _ _ _ ?_)
    (sum_additive (termBody g) (termBody h) (succ m) (pairT m y) (pairT m z))
  ipra_enter [hi] using [subst_pairT]
  ipra_scope i _ _ shifting [m,x,y,z]
  exact ipra_chain [
    term_at f m' x' i,
    multiply_congr (.eqRefl _) (ha.allOpen.wk.impE hi),
    multiply_add _ _ _,
    ← add_congr (term_at g m' y' i) (term_at h m' z' i),
    ← added_term _ _ _ _ _]

theorem transform_scale (f g : PTm 2) (m x y c : PTm n)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ multiply (Syn.shift c) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] transform f m x ≐ multiply c (transform g m y) := by
  refine Prf.eqTrans (sum_eq _ _ _ _ _ ?_) (sum_homogeneous (termBody g) (succ m) c (pairT m y))
  ipra_enter [hi] using [subst_pairT]
  ipra_scope i _ _ shifting [m,x,y]
  exact ipra_chain [
    term_at f m' x' i,
    multiply_congr (.eqRefl _) (hs.allOpen.wk.impE hi),
    ← multiply_associative _ _ _,
    multiply_congr (multiply_commutative _ _) (.eqRefl _),
    multiply_associative _ _ _,
    ← multiply_congr (.eqRefl _) (term_at g m' y' i),
    ← scaled_term _ _ _ _]

theorem transform_last (f : PTm 2) (m x : PTm n)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ scalarZero)) :
    Γ ⊢[PRAAx] transform f m x ≐ recode (inst2 f m x) := by
  have prefixZero : Γ ⊢[PRAAx] sum (termBody f) m (pairT m x) ≐ scalarZero := by
    refine RationalSumZero.sum_of_zero _ _ _ ?_
    ipra_enter [hi] using [subst_pairT,subst_scalarZero]
    exact ipra_chain [term_at f _ _ _, multiply_congr (.eqRefl _) (hz.allOpen.wk.impE hi),
      RationalDivision.multiply_zero_right _]
  exact ipra_chain [
    RationalFiniteSum.sum_succ (termBody f) m (pairT m x),
    add_congr prefixZero (term_at f m x m),
    add_commutative _ _,
    RationalSumZero.add_zero_right _ (multiply_guard _ _),
    multiply_congr (coeff_self m) (.eqRefl _),
    RationalDivision.multiply_one_left _]

theorem transform_last_of_guard (f : PTm 2) (m x : PTm n)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ scalarZero))
    (hw : Γ ⊢[PRAAx] wellFormed (inst2 f m x)) :
    Γ ⊢[PRAAx] transform f m x ≐ inst2 f m x :=
  (transform_last f m x hz).eqTrans (normalize_fixed_point _ hw)

#print axioms transform_add
#print axioms transform_scale
#print axioms transform_last
#print axioms transform_last_of_guard

end LeanProofs.IPRA.Analysis.RationalBinomial
