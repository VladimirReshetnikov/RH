import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DyadicPowerDiscrepancy
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SortedReciprocalGap
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalThresholdComparison

/-! # A threshold gap from a power saving in natural counts

At every positive threshold v below an occupied size, require
the positive difference Δ of two counts to satisfy Δ^e ≤ H^e v^(e−1).
Sorting is only needed later, when passing to arbitrary prefixes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalFiniteSum (dyadicCost)
open ReciprocalThreshold (excess dyadicExcess)

def powerExcess (M : PRAModel) (x : M.V) (u a b : PTm 2) (K H e : PTm 1) : Prop :=
  ∀ i, lt i K ∈ theory M x → ∀ v, le one v ∈ theory M x → lt v (inst2 u i (var 0)) ∈ theory M x →
    le (pw (excess a b u K (var 0) v) e) (pw H e * pw v (pred e)) ∈ theory M x

variable {M : PRAModel} {x : M.V} {a b u : PTm 2} {K H e i : PTm 1}

theorem powerExcess.dyadic (raw : powerExcess M x u a b K H e)
    (he : le one e ∈ theory M x) (hi : lt i K ∈ theory M x)
    (pos : le one (inst2 u i (var 0)) ∈ theory M x) :
    dyadicExcess M x a b u K (var 0) H e (pred (inst2 u i (var 0))) := by
  intro v hv low j large
  have small : lt v (inst2 u i (var 0)) ∈ theory M x := by
    ipra_derive [low,pos]
    exact lt_congr (.eqRefl _) (Common.pos_of_one_le pos).eqSymm (Order.lt_succ_of_le low)
  exact ipra_fact [he,bound := raw i hi v hv small,large] => dyadic_of_power he bound large

theorem powerExcess.compare (raw : powerExcess M x u a b K H e)
    (back : powerExcess M x u b a K H e) (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x)
    (size : ∀ i, lt i K ∈ theory M x → le one (inst2 u i (var 0)) ∈ theory M x) :
    thresholdGap M x u a b K (dyadicCost H e) := by
  intro i hi
  exact (raw.dyadic he hi (size i hi)).compare (back.dyadic he hi (size i hi)) hH he

#print axioms powerExcess.dyadic
#print axioms powerExcess.compare

end LeanProofs.IPRA.Analysis.BinaryDamping
