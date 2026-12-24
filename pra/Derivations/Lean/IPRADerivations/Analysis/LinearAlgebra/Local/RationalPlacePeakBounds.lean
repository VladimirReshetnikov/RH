import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePeaks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceExpansion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceMixedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceContraction

/-! # Deriving the height tests from evaluations at one precision -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q : PTm 1} {V : PTm 2}
variable {f : PlaceSizes} {d : PeakSchedule}

/-- The same estimates supply the expansion and mixed product bounds
needed to control every exponent difference. -/
theorem PlacePeaks.bounds (peaks : PlacePeaks M x p S n q V f d)
    (h : PlaceComparison M x p n q f) (budget : PlaceBudget M x p f d)
    (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n) :
    PeakBounds M x p S n q V d.B d.C d.T := by
  have a (i j : PTm 1) : UnitColumn M x p (peakCell p S n q V i j) :=
    t.orbitMonomial_unit _ n u
  have size (i j : PTm 1) (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :=
    h.size_le (a i j) (peaks.cap i j hi hj) budget.max
  refine ⟨budget.positive,budget.gap,
    h.inverse_bound t.source (t.orbitMonomial_unit one n u) budget.posW peaks.all peaks.whole
      budget.small budget.cost,?_,?_,?_⟩
  · intro i j hi hj
    exact h.first_size (a i j) hi hj (peaks.high i j hi hj) budget.floor
  · intro i j k l hi hj hk hl
    by_cases e : (i ≐ k) ∈ theory M x ∧ (j ≐ l) ∈ theory M x
    · exact .inl e
    exact .inr (h.mixed_product t.source (a i j) (a k l) (size i j hi hj) (size k l hk hl)
      (peaks.cap i j hi hj) (peaks.cap k l hk hl) (peaks.separate hi hj hk hl e) budget.mix)
  · intro z b
    obtain ⟨i,j,hi,hj,low⟩ := h.large b
    exact ⟨i,j,hi,hj,h.expand_at t.source (a i j) b hi hj (size i j hi hj)
      (peaks.high i j hi hj) low budget.gain⟩

/-- Choosing a place detecting the height of y fixes one cell that
works for every subsequent multiplier. -/
theorem PlacePeaks.choose (peaks : PlacePeaks M x p S n q V f d)
    (h : PlaceComparison M x p n q f) (budget : PlaceBudget M x p f d)
    (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    {y : PTm 1} (b : UnitColumn M x p y) :
    ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      let v := peakCell p S n q V i j
      le (unitSize p.d p.D v) d.A ∈ theory M x ∧ UnitContraction M x p v y d.C d.J := by
  obtain ⟨i,j,hi,hj,low⟩ := h.large b
  have a : UnitColumn M x p (peakCell p S n q V i j) := t.orbitMonomial_unit _ n u
  have cap := h.size_le a (peaks.cap i j hi hj) budget.max
  exact ⟨i,j,hi,hj,cap,h.contraction t.source a b cap hi hj low
    (peaks.cap i j hi hj i j hi hj) (peaks.other i j hi hj) budget.away budget.same budget.loss⟩

#print axioms PlacePeaks.bounds
#print axioms PlacePeaks.choose

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
