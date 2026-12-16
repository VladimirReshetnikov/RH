import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenWeightsTable

/-! # Exact products of the two weights and the common denominator -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (lifts subst_lifts)
open SpreadBesselColumns (numerator subst_numerator)
open SpreadBesselFactorials (series subst_series)
open SpreadNeighborRankWeights.Program (factorials)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace PlaceData

variable {f y : PTm n}

theorem degree_product (s : PlaceData) (hu : Γ ⊢[PRAAx] le (inst1 s.marked y) f) :
    let k := inst1 s.order y
    let ρ := inst1 s.rank y
    let w := inst1 s.off y
    let u := inst1 s.marked y
    let h := inst1 s.gap y
    Γ ⊢[PRAAx] ap2 (prodF s.table.degree) f y ≐
      SpreadBesselDegree.product k (lifts ρ) (inst1 s.base y) w h u f *
        pw (cellNum (inst1 s.piBottom y) k ρ) f := by
  intro k ρ w u h
  refine (TwoBlock.product s.marked (s.degreeAt s.base) (s.degreeAt s.off) hu).eqTrans ?_
  rw [degree_at,degree_at]
  unfold SpreadBesselDegree.product k ρ w u h
  ipra_pow_eq with [eq_add_of_le hu]

theorem degree_bound (s : PlaceData) (hu : Γ ⊢[PRAAx] le (inst1 s.marked y) f) :
    Γ ⊢[PRAAx] degreeBound (ap2 (prodF s.table.degree) f y) (ap2 (prodF s.table.unit) f y)
      (inst1 s.piTop y) (inst1 s.piBottom y) (inst1 s.base y) (inst1 s.off y) (inst1 s.gap y)
      (inst1 s.marked y) (inst1 s.order y) f (inst1 s.rank y) := by
  have e := s.degree_product hu
  dsimp only at e
  unfold degreeBound
  ipra_rw [e,unit_product]
  ipra_le!

private theorem weight_positive (s : PlaceData) (a : PTm 1)
    (ha : Γ ⊢[PRAAx] le one (inst1 a y)) (hk : Γ ⊢[PRAAx] le one (inst1 s.order y))
    (hh : Γ ⊢[PRAAx] le (inst1 s.order y) (inst1 s.gap y))
    (hv : Γ ⊢[PRAAx] le one (inst1 s.piBottom y)) :
    Γ ⊢[PRAAx] le one (inst1 (s.degreeAt a) y) := by
  rw [degree_at]
  have pos := bessel_numerator_lower _ (lifts (inst1 s.rank y)) (inst1 a y) _ hk hh
  exact Common.one_le_mul _ _ (le_trans (pw_one_le ha _) pos)
    (Common.one_le_mul _ _ (SpreadBesselFactorials.positive _ _) (pw_one_le hv _))

theorem degree_positive (s : PlaceData) (i : PTm n)
    (hb : Γ ⊢[PRAAx] le one (inst1 s.base y)) (hw : Γ ⊢[PRAAx] le one (inst1 s.off y))
    (hk : Γ ⊢[PRAAx] le one (inst1 s.order y)) (hh : Γ ⊢[PRAAx] le (inst1 s.order y) (inst1 s.gap y))
    (hv : Γ ⊢[PRAAx] le one (inst1 s.piBottom y)) :
    Γ ⊢[PRAAx] le one (inst2 s.table.degree i y) :=
  TwoBlock.positive _ _ _ i (s.weight_positive _ hb hk hh hv) (s.weight_positive _ hw hk hh hv)

#print axioms degree_bound
#print axioms degree_positive

end PlaceData
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
