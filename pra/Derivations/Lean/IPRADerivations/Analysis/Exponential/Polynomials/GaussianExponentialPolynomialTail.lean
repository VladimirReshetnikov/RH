import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialPolynomialBounds
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialLinearCutoff
import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianBalancedRadiusArithmetic
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # A common linear exponential cutoff for a sum of products

For N rows the cutoff grows linearly in the exponent bound B and
logarithmically in the amplitude bound A, N, and the target denominator Q.
The same degree works for every point of the unit disk and every
family respecting these two bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum

open_ipra

open GaussianBalancedRadiusSyntax (unit unit_positive subst_unit)
open GaussianExponentialLinearCutoff (cutoff subst_cutoff scalar_sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (bounded subst_bounded distanceBounded subst_distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength subst_binaryLength binary_length_correct)
open QSumTactics (qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {A B N x z i : PTm n}

def order (N A B Q : PTm n) := cutoff B (binaryLength (N*A*Q))

ipra_subst order [subst_cutoff,subst_binaryLength,PTm.subst_mul]

private theorem term_distance (p t : PTm n)
    (ha : Γ ⊢[PRAAx] le (cost (fstT f) N x) A) (hb : Γ ⊢[PRAAx] le (cost (sndT f) N x) B)
    (hi : Γ ⊢[PRAAx] lt i N) (hz : Γ ⊢[PRAAx] bounded z one one) :
    let K := cutoff B p
    Γ ⊢[PRAAx] distanceBounded (inst2 (valueBody f) i (valueData (K+t) x z))
      (inst2 (valueBody f) i (valueData K x z)) A (unit p) := by
  intro K
  have h := row_bounds f N x z i hi hz ha hb
  have err := scalar_sum_distance _ B p K (K+t) h.andE₂ (le_succ_self K) (le_add_right K t)
  exact distance_congr (body_at f (K+t) x z i).eqSymm (body_at f K x z i).eqSymm
    (Common.mul_one_right _) (.eqRefl _) (distance_mul_left_one (unit_positive p) h.andE₁ err)

theorem sum_distance (p t : PTm n)
    (ha : Γ ⊢[PRAAx] le (cost (fstT f) N x) A) (hb : Γ ⊢[PRAAx] le (cost (sndT f) N x) B)
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    let K := cutoff B p
    Γ ⊢[PRAAx] distanceBounded (values f (K+t) N x z) (values f K N x z) (N*A) (unit p) := by
  intro K
  refine qsum_distance_bounded (valueBody f) (valueBody f) N (valueData (K+t) x z)
    (valueData K x z) A _ (unit_positive p) ?_
  unfold K
  ipra_enter [hi] with [hz,ha,hb] using [subst_bounded,subst_distanceBounded,subst_inst2,
    subst_valueData,subst_cutoff,subst_cost,PTm.subst_add,subst_unit]
  exact term_distance (Syn.shift p) (Syn.shift t) ha hb hi hz

theorem cutoff_distance (Q t : PTm n)
    (ha : Γ ⊢[PRAAx] le (cost (fstT f) N x) A) (hb : Γ ⊢[PRAAx] le (cost (sndT f) N x) B)
    (hq : Γ ⊢[PRAAx] le one Q) (hz : Γ ⊢[PRAAx] bounded z one one) :
    let K := order N A B Q
    Γ ⊢[PRAAx] distanceBounded (values f (K+t) N x z) (values f K N x z) one Q := by
  let p := binaryLength (N*A*Q)
  have pay := (binary_length_correct (Γ := Γ) (N*A*Q)).andE₁
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive p) hq
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) (sum_distance p t ha hb hz)

#print axioms sum_distance
#print axioms cutoff_distance

end LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum
