import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! # Products with a centered two-valued factor

Suppose X and Y have zero sum. At each index where X is not
−b, require Y to take the fixed value a. The product then sums
to the number of indices times a b. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.GaussianCenteredProduct

open_ipra
open GaussianRationalHorner (qzero qadd qmul subst_qadd subst_qmul subst_qzero)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y a b : PTm n}

theorem hit (x b : PTm n) (h : Γ ⊢[PRAAx] y ≐ a) :
    Γ ⊢[PRAAx] qmul x y ≐ qadd (qmul a x) (qmul b (qsub a y)) := by
  ipra_rw [h] using [subst_qmul,subst_qadd,subst_qsub]
  ipra_gauss_eq

theorem miss (y a : PTm n) (h : Γ ⊢[PRAAx] x ≐ qsub qzero b) :
    Γ ⊢[PRAAx] qmul x y ≐ qadd (qmul a x) (qmul b (qsub a y)) := by
  ipra_rw [h] using [subst_qmul,subst_qadd,subst_qsub]
  ipra_gauss_eq

theorem centered_sum (P X Y : PTm 2) (N u x y a b : PTm n)
    (hx : Γ ⊢[PRAAx] sum X N x ≐ qzero) (hy : Γ ⊢[PRAAx] sum Y N y ≐ qzero)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 P (var 0) (Syn.shift u) ≐
      qadd (qmul (Syn.shift a) (inst2 X (var 0) (Syn.shift x)))
        (qmul (Syn.shift b) (qsub (Syn.shift a) (inst2 Y (var 0) (Syn.shift y)))))) :
    Γ ⊢[PRAAx] sum P N u ≐ natScale N (qmul b a) := by
  have v : Γ ⊢[PRAAx] sum P N u ≐ qadd (qmul a (sum X N x))
      (qmul b (qsub (sum constantBody N a) (sum Y N y))) := by
    ipra_qsum_congr [hi]
    exact h.allOpen.wk.impE hi
  refine v.eqTrans ?_
  have c : Γ ⊢[PRAAx] sum constantBody N a ≐ natScale N a := constant_sum _ _
  ipra_rw [hx,hy,c] using [subst_qmul,subst_qadd,subst_qsub]
  ipra_gauss_eq

#print axioms centered_sum

end LeanProofs.IPRA.Analysis.GaussianCenteredProduct
