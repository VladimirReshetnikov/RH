import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorField
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexSize

/-! # Finite indices for trace orders

A valid trace order gives an integral multiplication table. We record
separately that the unit is integral, that the table defines a field
and that the structure constants have bounded magnitude. These data
allow a common multiple for every quotient respecting the operation. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.Combinatorics.TranslationLabels (onto completion)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto)
open RationalBoundedInputs (capacity capacity_two commonOrder common_bounds binary_size
  respects dvd_commonOrder)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : TraceOrder n} {c R y x a : PTm n}

def indexCount (A : TraceOrder n) (c : PTm n) :=
  RationalBoundedInputs.size A.dim (capacity A.dim c)

def indexOrder (A : TraceOrder n) (c : PTm n) :=
  commonOrder A.E A.a A.dim (capacity A.dim c)

structure IndexData (Γ : List (Fm PTm n)) (A : TraceOrder n) (c : PTm n) : Prop where
  valid : Γ ⊢[PRAAx] A.valid
  field : Γ ⊢[PRAAx] A.field
  unit : Γ ⊢[PRAAx] integerRect A.a A.dim one
  entries : Γ ⊢[PRAAx] boundedEntries A.E A.dim A.dim c
  dimension : Γ ⊢[PRAAx] le two A.dim
  positive : Γ ⊢[PRAAx] le one c

namespace IndexData

theorem bounds (h : IndexData Γ A c) :
    Γ ⊢[PRAAx] le one (A.indexOrder c) ⋏ le (A.indexOrder c) (A.indexCount c) :=
  common_bounds _ _ _ (le_trans Common.one_le_two (capacity_two h.dimension h.positive))

theorem bits (h : IndexData Γ A c) (ha : Γ ⊢[PRAAx] le one a)
    (hx : Γ ⊢[PRAAx] le (a+a+one) x) (hm : Γ ⊢[PRAAx] le A.dim (pw x a))
    (hc : Γ ⊢[PRAAx] le c x) :
    Γ ⊢[PRAAx] le one (A.indexOrder c) ⋏ le (A.indexOrder c) (pw two (pw x (a+a+num 3))) :=
  .andI h.bounds.andE₁ (le_trans h.bounds.andE₂ (binary_size ha hx hm hc))

theorem dvd (h : IndexData Γ A c) (f : PTm 2) (g : PTm 3)
    (hf : Γ ⊢[PRAAx] boundedInto f (A.indexCount c) R y)
    (sur : Γ ⊢[PRAAx] onto f (A.indexCount c) R y)
    (law : Γ ⊢[PRAAx] completion g R y)
    (compat : Γ ⊢[PRAAx] respects f g A.E A.a A.dim (capacity A.dim c) y) :
    Γ ⊢[PRAAx] dvd R (A.indexOrder c) :=
  dvd_commonOrder f g h.field h.valid.andE₂.andE₂.andE₁ h.unit h.valid.andE₁
    (capacity_two h.dimension h.positive) h.entries (le_refl _) hf sur law compat

#print axioms bounds
#print axioms bits
#print axioms dvd

end IndexData
end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
