import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTriple
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTriData

/-! Expand the inner Cauchy product by carrying the fixed outer factor
through each row of the triangle i+j ≤ m. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem carry_row (f g h : PTm 2) (q F R S x y z m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicMul q F R S (inst2 f i x) (cauchy g h q F R S y z (monus m i)) ≐
      residueVectorSumFold (tripleBody f g h) q F (succ (monus m i))
        (pairT i (tripleData q F R S x y z m)) := by
  unfold cauchy
  refine fold_product _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hj] using [subst_crossData,subst_tripleData,subst_inst2]
  exact (product_congr _ _ _ (.eqRefl _) (cross_at g h _ _ _ _ _ _ _ _)).eqTrans
    (triple_at f g h _ _ _ _ _ _ _ _ _ _).eqSymm

theorem cauchy_triangle (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] cauchy f (productBody g h) q F R S x (productData q F R S y z) m ≐
      triangle (tripleBody f g h) q F (tripleData q F R S x y z m) m := by
  unfold cauchy triangle
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hq] using [subst_crossData,subst_productData,subst_triData,subst_tripleData]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (tri_at _ _ _ _ _ _).eqSymm)
  exact (product_congr _ _ _ (.eqRefl _) (product_at g h _ _ _ _ _ _ _)).eqTrans
    (carry_row f g h _ _ _ _ _ _ _ _ _ hq)

#print axioms cauchy_triangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
