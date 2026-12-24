import IPRADerivations.Foundations.HistogramFiberProduct
import IPRADerivations.Foundations.HistogramPrefixCount
import IPRADerivations.Foundations.ExponentOrder
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Counting a fiber by a lower bound on its weights

A lower bound B on the weights at the matching keys contributes
one factor B for each such key. Other weights are unrestricted. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open GeneratedModels (theory mem_neg_iff)
open GeneratedModels.TermHull (bounded_induction BoundedTest)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {g w : PTm 2} {J y u B d : PTm 1}

theorem fiber_power_le
    (low : ∀ i, lt i J ∈ theory M x → (inst2 g i y ≐ u) ∈ theory M x →
      le B (inst2 w i y) ∈ theory M x) :
    le (pw B (count g J y u)) (fiberProduct g w J y u) ∈ theory M x := by
  let φ := le (pw (Syn.shift B) (count g (var 0) (Syn.shift y) (Syn.shift u)))
    (fiberProduct g w (var 0) (Syn.shift y) (Syn.shift u))
  refine bounded_induction (M := M) (x := x)
    (P := fun i => le (pw B (count g i y u)) (fiberProduct g w i y u) ∈ theory M x)
    J (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,subst_le,pw,subst_ap2,subst_count,subst_fiberProduct,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift]
  · ipra_derive []
    ipra_rw [count_zero,pw_zero,fiberProduct_zero] using [pw,subst_ap2]
    exact le_refl _
  · intro i hi ih
    by_cases hit : (inst2 g i y ≐ u) ∈ theory M x
    · ipra_derive [hit,ih,l := low i hi hit]
      ipra_rw [count_take hit,pw_succ,fiberProduct_take w hit] using [pw,subst_ap2]
      exact Common.mul_le_mul ih l
    · ipra_derive [miss := mem_neg_iff.mpr hit,ih]
      ipra_rw [count_skip miss,fiberProduct_skip w miss] using [pw,subst_ap2]
      exact ih

theorem count_of_fiber_dvd (base : le two B ∈ theory M x)
    (low : ∀ i, lt i J ∈ theory M x → (inst2 g i y ≐ u) ∈ theory M x →
      le B (inst2 w i y) ∈ theory M x)
    (div : dvd (fiberProduct g w J y u) (pw B d) ∈ theory M x) :
    le (count g J y u) d ∈ theory M x := by
  ipra_derive [base,bound := fiber_power_le low,div]
  have pos := pw_one_le (le_trans Common.one_le_two base) d
  exact ExponentOrder.exponent_le base (le_trans bound (dvd_le_of_pos div (Common.pos_of_one_le pos)))

#print axioms fiber_power_le
#print axioms count_of_fiber_dvd

end LeanProofs.IPRA.Foundations.NaturalHistogram
