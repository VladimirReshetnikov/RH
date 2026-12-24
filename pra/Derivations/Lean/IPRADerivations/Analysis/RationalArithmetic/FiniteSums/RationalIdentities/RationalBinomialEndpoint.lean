import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialTransform

/-! # An endpoint correction for the binomial transform

The diagonal weight is one. A correction at the last index therefore
passes unchanged through the transform, even for raw rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalBinomial

open_ipra
open RationalAlgebra (add_congr add_associative add_commutative multiply_congr multiply_add)
open RationalArithmetic (add)
open RationalDivision (multiply_one_left add_rationalEq_congr rationalEq_recode rationalEq_refl)
open RationalFiniteSum (sum)
open RationalKernel (sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transform_endpoint (f g : PTm 2) (m x y a : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)))
    (hm : Γ ⊢[PRAAx] inst2 f m x ≐ add a (inst2 g m y)) :
    Γ ⊢[PRAAx] transform f m x ≐ add a (transform g m y) := by
  have hprev : Γ ⊢[PRAAx] sum (termBody f) m (pairT m x) ≐ sum (termBody g) m (pairT m y) := by
    refine sum_eq _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT]
    exact ipra_chain [term_at f _ _ _, multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi),
      ← term_at g _ _ _]
  have hlast : Γ ⊢[PRAAx] inst2 (termBody f) m (pairT m x) ≐
      add a (inst2 (termBody g) m (pairT m y)) := by
    exact ipra_chain [
      term_at f m x m,
      multiply_congr (.eqRefl _) hm,
      multiply_add _ _ _,
      add_congr (multiply_congr (coeff_self m) (.eqRefl a)) (term_at g m y m).eqSymm,
      add_congr (multiply_one_left a) (.eqRefl _),
      add_rationalEq_congr (rationalEq_recode a) (rationalEq_refl _)]
  exact ipra_chain [
    RationalFiniteSum.sum_succ (termBody f) m (pairT m x),
    add_congr hprev hlast,
    ← add_associative _ _ _,
    add_congr (add_commutative _ _) (.eqRefl _),
    add_associative _ _ _,
    ← add_congr (.eqRefl a) (RationalFiniteSum.sum_succ (termBody g) m (pairT m y))]

#print axioms transform_endpoint

end LeanProofs.IPRA.Analysis.RationalBinomial
