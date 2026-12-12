import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussOrbitRows

/-! For any slope the translated rounded sum has size at most
q(1+2/W). For nonzero slope the length-q cycle cancels down to
4q/W, including when the slope and conductor have a common factor. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborSeries (cycleBody cycle_at orbitData subst_orbitData)
open GaussianRationalFiniteSum (sum sum_multiply multiplyBody)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr norm_from_distance_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalMetric (bounded)
open CharacterAdditiveCycleCancellation (body data subst_data)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbitSum (Q W : PTm 1) (α a x : PTm n) :=
  sum (cycleBody (entry Q W)) (inst1 Q x) (orbitData (inst1 Q x) α a x)

theorem full (Q W : PTm 1) (α a x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x)) :
    Γ ⊢[PRAAx] bounded (orbitSum Q W α a x) (inst1 Q x*(inst1 W x+two)) (inst1 W x) := by
  refine GaussianScalarExponentialProductTail.sum_bound _ _ _ _ _ hw ?_
  unfold GaussianScalarExponentialProductTail.termsBounded
  ipra_enter [_hj] with [hq,hw] using [subst_orbitData,subst_inst1]
  refine bound_congr (cycle_at _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) ?_
  rw [entry_at]
  exact rounded_radius _ _ _ hq hw (div_mod_at (Common.pos_of_one_le hq)).andE₂

theorem cancelled (Q W : PTm 1) (α a x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (ha : Γ ⊢[PRAAx] lt a (inst1 Q x)) (hk : Γ ⊢[PRAAx] le one (rem α (inst1 Q x))) :
    Γ ⊢[PRAAx] bounded (orbitSum Q W α a x) (num 4*inst1 Q x) (inst1 W x) := by
  let q := inst1 Q x
  let w := inst1 W x
  let u := data (clock q w) q α
  let v := orbitData q α a x
  have d := GaussianRationalRiemannRefinement.sum_distance (multiplyBody body)
    (cycleBody (entry Q W)) q (pairT (sample q w a) u) v two w hw (by
      unfold GaussianRationalRiemannRefinement.termsDistance
      dsimp only [v,u,q,w]
      ipra_enter [_hj] with [hq,hw,ha] using [subst_orbitData,subst_data,subst_clock,
        subst_sample,subst_inst1]
      exact orbit_row Q W _ _ _ _ hq hw ha)
  have b := bounded_product_one_left hw (cap q w a hq ha) (cycle q w α hq hw hk)
  have k := distance_congr (sum_multiply _ _ _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _) d
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same hw (distance_symmetric _ _ _ _ hw k) b)

#print axioms full
#print axioms cancelled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
