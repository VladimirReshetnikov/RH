import IPRADerivations.Algebra.FiniteSeries.SumStrides
import IPRADerivations.Algebra.FiniteSeries.CopyConstant
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.WeightedSum
import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Lift a constant-weight sum from the sums along each stride

Individual rows can lie outside the image. The natural weight
is applied once after adding all the base rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_copy_sum (f : PTm 2) (q F N w m a x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetSum f q F N (w*m) x) ≐
      weightedSum f q F N (w*m) (copyWeights m w (constantWeights m a)) x := by
  refine jet_sum_scale f (weightedBody f) _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] using [subst_weightedData,subst_copyWeights,subst_constantWeights]
  refine Prf.eqTrans ?_ (weighted_at _ _ _ _ _ _ _).eqSymm
  exact jet_scale_congr _ _ _ (copy_constant_weight_at _ _ _ _ hi).eqSymm (.eqRefl _)

theorem map_strided_sum (g b f : PTm 2) (q D B T p F R S y N w m a z x : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hom : Γ ⊢[PRAAx] coeffHom g q D B T p F R S y)
    (sca : Γ ⊢[PRAAx] homScale g q D p F y a a)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift w) ⟶
      jetMap g (Syn.shift N) (Syn.shift y) (inst2 b (var 0) (Syn.shift z)) ≐
        jetSum (strideCell f) (Syn.shift p) (Syn.shift F) (Syn.shift N) (Syn.shift m)
          (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x))))) :
    Γ ⊢[PRAAx] jetMap g N y (jetScale q D N a (jetSum b q D N w z)) ≐
      weightedSum f p F N (w*m) (copyWeights m w (constantWeights m a)) x := by
  refine (jet_map_scale g _ _ _ _ _ _ _ _ sca).eqTrans
    (Prf.eqTrans ?_ (scale_copy_sum f p F N w m a x hp))
  refine jet_scale_congr _ _ _ (.eqRefl _) (Prf.eqTrans ?_ (jet_sum_strides f p F N w m x hp).eqSymm)
  refine jet_map_sum g b (nestedBody (strideCell f)) q D B T p F R S y N w z
    (nestedData p F N m (pairT w x)) hom ?_
  ipra_enter [hc] using [subst_nestedData]
  exact (rows.allOpen.wk.impE hc).eqTrans (nested_at _ _ _ _ _ _ _).eqSymm

#print axioms scale_copy_sum
#print axioms map_strided_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
