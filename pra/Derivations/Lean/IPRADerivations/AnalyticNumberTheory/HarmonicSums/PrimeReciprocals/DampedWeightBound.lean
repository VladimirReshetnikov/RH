import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalWeightBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DampedPrimeProduct

/-! # Passing from damped factors to the original selected prime weight

Only the first N rows are required to have prime values. For each
selected row in that prefix the multiplier is the damped inverse factor
raised to r. The remaining rows need only the comparison bound. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open WeightedSelection (selected base weight denominator)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalFiniteProduct (product adjusted weighted_prefix)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalSignedInteger (natCode)

theorem scale_positive {n : ℕ} {Γ : List (Fm PTm n)} (q : PTm 2) (m D : PTm 1) (i y : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (scale q m D) i y) := by
  simp only [scale,inst2,pw,subst_ap2,PTm.subst_succ]
  exact pw_one_le (Common.one_le_succ _) _

variable {M : PRAModel} {x : M.V} {U q : PTm 2} {N J y X d L : PTm 1}

theorem Family.weight_bound (m D : PTm 1) (F G W : PTm 2) (r a H h : PTm 1)
    (family : Family M x U q N y y X d) (cut : le N J ∈ theory M x)
    (hd : le one (inst1 D y) ∈ theory M x)
    (pos : le one (X * inst1 m y) ∈ theory M x)
    (size : le X (pw two L) ∈ theory M x) (width : le (num 12*d*L) (inst1 m y) ∈ theory M x)
    (rows : ∀ i, lt i J ∈ theory M x →
      (rationalLE scalarZero (inst2 F i y) ⋏ rationalLE (inst2 F i y) (inst2 G i y) ⋏
        rationalLE scalarOne (inst2 G i y)) ∈ theory M x)
    (chosen : ∀ i, lt i N ∈ theory M x → selected M x W i y →
      adjusted (inst2 F i y) (inst2 (base U) i y) (inst2 (scale q m D) i y)
        (inst2 (removed q m D) i y) r ∈ theory M x)
    (low : rationalLE (fraction one two) (multiply (product F J y) H) ∈ theory M x)
    (cap : rationalLE (product G J y) (natCode a) ∈ theory M x)
    (nonneg : rationalLE scalarZero H ∈ theory M x)
    (high : rationalLE H (natCode h) ∈ theory M x) :
    le (pw (weight U W N y) r) (two*a*pw (two * denominator U N y) r*h) ∈ theory M x := by
  have comp := weighted_prefix F G U W (scale q m D) (removed q m D) cut rows
    (fun i _ => by ipra_derive []; exact scale_positive _ _ _ _ _) chosen
  have damp := Family.damped m D W family hd pos size width
  ipra_derive [comp,damp,low,cap,nonneg,high]
  refine RationalFiniteProduct.weight_bound comp ?_ damp low cap nonneg high
  apply prod_one_le_bounded
  ipra_enter [_hi]
  exact scale_positive _ _ _ _ _

#print axioms scale_positive
#print axioms Family.weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
