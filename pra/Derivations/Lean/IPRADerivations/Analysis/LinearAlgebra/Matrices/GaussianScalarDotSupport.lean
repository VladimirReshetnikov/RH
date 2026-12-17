import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail

/-! # Gaussian dot products supported on a prefix or a single index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul qzero canonical_congr qmul_canonical)
open GaussianRationalSingleTerm (othersZero sum_single)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_dot_prefix (A B k l t i : PTm n) (hk : Γ ⊢[PRAAx] le k l)
    (tail : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift l) ⟶ le (Syn.shift k) (var 0) ⟶
      qmul (cell (Syn.shift A) (Syn.shift t) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift i)) ≐ qzero)) :
    Γ ⊢[PRAAx] scalarDot A B l t i ≐ scalarDot A B k t i := by
  refine sum_without_zero_tail scalarBody _ _ (scalarData A B t i) hk ?_
  unfold zeroTail
  ipra_enter [hj,low]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((tail.allOpen.wk.wk.impE hj).impE low)

theorem scalar_dot_single (A B j l t i : PTm n) (hj : Γ ⊢[PRAAx] lt j l)
    (off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift l) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      qmul (cell (Syn.shift A) (Syn.shift t) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift i)) ≐ qzero)) :
    Γ ⊢[PRAAx] scalarDot A B l t i ≐ qmul (cell A t j) (cell B j i) := by
  have at_j := scalar_body_at (Γ := Γ) A B t i j
  refine (sum_single scalarBody _ _ _ hj ?_ (canonical_congr at_j (qmul_canonical _ _))).eqTrans at_j
  unfold othersZero
  ipra_enter [hu,ne]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((off.allOpen.wk.wk.impE hu).impE ne)

#print axioms scalar_dot_prefix
#print axioms scalar_dot_single

end LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
