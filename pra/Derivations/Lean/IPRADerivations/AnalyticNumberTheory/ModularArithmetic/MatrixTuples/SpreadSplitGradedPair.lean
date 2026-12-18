import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularGraded
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPairSum

/-! # Additivity of the first-step trace on unitriangular products

The constant and quadratic parts of (I+X)(I+Y) have zero pairing
with a matrix supported on the opposite first step. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2} {p N s b x y z : PTm n}

theorem pair_affine (x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] backStep L p N s z b) :
    Γ ⊢[PRAAx] tracePair p N s b (affine p N s x) ≐ tracePair p N s b x := by
  refine (pair_sum _ _ _ _ _ _ hp).eqTrans ?_
  refine (congrAp2 remF ((congrAdd (backStep_identity hp h) (.eqRefl _)).eqTrans
    (zero_add _)) (.eqRefl _)).eqTrans ?_
  exact Euler.rem_small hp (pair_lt _ _ _ _ _ hp)

theorem pair_affine_product (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hy : Γ ⊢[PRAAx] lt y (volume p N s))
    (h : Γ ⊢[PRAAx] backStep L p N s z b)
    (u : Γ ⊢[PRAAx] increasing L p N s z x) (v : Γ ⊢[PRAAx] increasing L p N s z y) :
    Γ ⊢[PRAAx] tracePair p N s b (product p N s (affine p N s x) (affine p N s y)) ≐
      rem (tracePair p N s b x + tracePair p N s b y) p := by
  let a := affine p N s x
  have e : Γ ⊢[PRAAx] product p N s a (affine p N s y) ≐
      addTuples p N s a (addTuples p N s y (product p N s x y)) := by
    refine (product_sum _ _ _ _ _ _ hp hn).eqTrans (add_congr _ _ _ ?_ ?_)
    · exact right_identity _ _ _ _ hp hn (add_lt _ _ _ _ _ hp hn)
    · exact (sum_product _ _ _ _ _ _ hp hn).eqTrans
        (add_congr _ _ _ (left_identity _ _ _ _ hp hn hy) (.eqRefl _))
  refine (pair_congr _ _ _ (.eqRefl b) e).eqTrans ((pair_sum _ _ _ _ _ _ hp).eqTrans ?_)
  refine congrAp2 remF (congrAdd (pair_affine x hp h) ?_) (.eqRefl _)
  refine (pair_sum _ _ _ _ _ _ hp).eqTrans ?_
  refine (congrAp2 remF ((congrAdd (.eqRefl _) (backStep_product hp h u v)).eqTrans
    (add_zero _)) (.eqRefl _)).eqTrans ?_
  exact Euler.rem_small hp (pair_lt _ _ _ _ _ hp)

#print axioms pair_affine
#print axioms pair_affine_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
