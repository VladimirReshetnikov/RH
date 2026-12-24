import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDyadicMajorant
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumScaledGap
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalThresholdError

/-! # Uniform comparison of weighted threshold counts

At v ≥ 2^(e j) assume that the excess is at most H v / 2^j.
The bound after summation depends on H and e alone. The two
directions are estimated separately. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ReciprocalThreshold

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE transitive reflexive)
open RationalArithmetic (add)
open RationalFiniteSum (sum dyadicCost dyadic_majorant upperGap_of_rows sum_gap)
open RationalOrderLaws (rationalLE_add_nonneg)
open RationalTwoSidedGap (gap)

def dyadicExcess (M : PRAModel) (x : M.V) (a b u : PTm 2) (K z H e m : PTm 1) : Prop :=
  ∀ v, le one v ∈ theory M x → le v m ∈ theory M x →
    ∀ j, le (pw two (e*j)) v ∈ theory M x →
      le (pw two j * excess a b u K z v) (H*v) ∈ theory M x

variable {M : PRAModel} {x : M.V} {a b u : PTm 2} {K z H e m : PTm 1}

theorem dyadicExcess.upper (raw : dyadicExcess M x a b u K z H e m)
    (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x) :
    rationalLE (sum (layer a u) m (pairT K z))
      (add (sum (layer b u) m (pairT K z)) (fraction (dyadicCost H e) one)) ∈ theory M x := by
  have cost := dyadic_majorant (f := errorBody a b u) (k := m) (y := pairT K z) hH he (by
    intro t ht j large
    have ok := raw (succ t) (by ipra_derive []; exact Common.one_le_succ _) ht j large
    exact ipra_fact [ok] => error_le a b u ok)
  have rows := upperGap_of_rows (M := M) (x := x) (f := layer a u) (g := layer b u)
    (h := errorBody a b u) (N := m) (y := pairT K z) (by
      intro t _
      ipra_derive []
      exact layer_le a b u K z t)
  ipra_derive [cost,rows]
  exact transitive (sum_gap rows) (rationalLE_add_nonneg (reflexive _) cost)

theorem dyadicExcess.compare (raw : dyadicExcess M x a b u K z H e m)
    (back : dyadicExcess M x b a u K z H e m)
    (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x) :
    gap (sum (layer a u) m (pairT K z)) (sum (layer b u) m (pairT K z))
      (fraction (dyadicCost H e) one) ∈ theory M x :=
  mem_and_iff.mpr ⟨raw.upper hH he,back.upper hH he⟩

#print axioms dyadicExcess.upper
#print axioms dyadicExcess.compare

end LeanProofs.IPRA.Analysis.ReciprocalThreshold
