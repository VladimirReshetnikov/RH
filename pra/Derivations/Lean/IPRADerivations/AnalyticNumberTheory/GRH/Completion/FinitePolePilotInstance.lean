import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotDisk

/-!
# The disk agreement on the generated family, with every analytic hypothesis discharged

`FinitePolePilotDisk.disk_agreement_at` is conditional on positivity of the quadrature, a germ
polynomial with its cap on the disk of radius four, the initial agreement on the inner disk, and
the floor for the Taylor arguments of the far nodes. This module supplies all of them for the
generated family of `FinitePolePilotFamily` (weights `2^-(17i+1)`, arguments `i`), with the germ
taken to be the Taylor polynomial of the long window itself:

* `germ_cap`: that polynomial is bounded by `2` on `|z| ≤ 4`, for every window and degree
  (from the moment bound `8^-j`);
* `germ_canonical`, `initial_agreement`: its coefficients are canonical and it agrees with itself;
* `argument_floor`: the node `M + i` has argument `M + i ≥ A` if `A ≤ M`.

`pilot_disk_agreement` is the resulting statement: for free `M`, `K`, `d`, `x`, `p`, `k`, `v`
and the clock of the step at `B = 2`, the Taylor polynomials of degree `d` of the windows `M`
and `M+K` agree within `2^-k` on the inner disk about the next center. Its hypotheses are only
order relations between the free numerical parameters and `|v| ≤ 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotInstance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product power)
open GaussianRootSchedule (binaryLength)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDecay (radius_order)
open FinitePolePilotDisk (innerAgreement disk_agreement_at)
open FinitePolePilotFamily (weightBody argumentBody argument_at weights_positive arguments_positive moment_bound)
open FinitePolePilotTail (argumentFloor)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_canonical evaluate_at subst_buffer)
open PrimeRemainderPositiveLaplaceDisk (diskBody diskData disk_body_at subst_diskData)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open PrimeRemainderTwoRadiusChain (clock)
open PrimeRemainderTwoRadiusPropagation (inputPrecision)
open PrimeRemainderTwoRadiusSum (decayingRows decaying_sum)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The germ of the pilot: the Taylor polynomial of degree `d` of the window of `N` nodes. -/
def germ (d N x : PTm n) : PTm n := buffer weightBody argumentBody d N x

private theorem cap_term (j N x z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (num 4) one) :
    Γ ⊢[PRAAx] bounded (inst2 (diskBody weightBody argumentBody) j (diskData z N x)) one (one*unit j) := by
  have four : Γ ⊢[PRAAx] pw two two ≐ num 4 := (Common.pw_two two).eqTrans (by ipra_ring)
  have fourPower : Γ ⊢[PRAAx] pw (num 4) j ≐ unit (two*j) :=
    (congrAp2 powF (.eqRefl _) four.eqSymm).eqTrans (pw_pow two two j)
  have hp : Γ ⊢[PRAAx] bounded (power z j) (pw (num 4) j) one :=
    GaussianRationalPowerDifference.bounded_power_integer z (num 4) j hz
  have prod := bounded_product (power z j) _ (pw (num 4) j) one one (unit (num 3*j)) (le_refl one)
    (unit_positive _) hp (moment_bound j N x)
  have pay : Γ ⊢[PRAAx] le (pw (num 4) j*one*(one*unit j)) (one*(one*unit (num 3*j))) :=
    le_of_eq_add (d := zero) ((show Γ ⊢[PRAAx] one*(one*unit (num 3*j)) ≐ unit (num 3*j) by ipra_ring).eqTrans
      ((congrAp2 powF (show Γ ⊢[PRAAx] num 3*j ≐ two*j+j by ipra_ring) (.eqRefl two)).eqTrans
        ((pw_add two (two*j) j).eqTrans ((congrMul fourPower.eqSymm (.eqRefl _)).eqTrans (by unfold unit; ipra_ring)))))
  exact bound_congr (disk_body_at weightBody argumentBody j N x z).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) (unit_positive _))
      (positive_product _ _ (le_refl one) (unit_positive _)) pay prod)

private theorem cap_point (d N x z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (num 4) one) :
    Γ ⊢[PRAAx] bounded (evaluate (germ d N x) z) two one := by
  have rows : Γ ⊢[PRAAx] decayingRows (diskBody weightBody argumentBody) (succ d) (diskData z N x) one one := by
    refine .allI (.impI ?_)
    have hz' : lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift z) (num 4) one := by
      simpa [Fm.shift,Syn.shift,one] using hz.shift.wk
    simpa [Syn.shift,subst_diskData,one] using cap_term (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift z) hz'
  have total := decaying_sum _ (succ d) (diskData z N x) one one (le_refl one) rows
  exact bound_congr (evaluate_at weightBody argumentBody d N x z).eqSymm (Common.mul_one_right two) (.eqRefl _) total

/-- The germ of the pilot is bounded by `2` on the disk of radius four. -/
theorem germ_cap (d N x : PTm n) : Γ ⊢[PRAAx] diskCap (germ d N x) (num 4) one two one := by
  unfold diskCap
  ipra_enter [hz] using [germ,subst_buffer]
  exact cap_point _ _ _ (var 0) hz

theorem germ_canonical (d N x : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (germ d N x) d (succ d) := by
  unfold canonicalCoefficients
  ipra_enter [hj] using [germ,subst_buffer]
  exact coefficient_canonical weightBody argumentBody _ _ _ (var 0) hj

/-- The long window agrees with its own polynomial at every precision. -/
theorem initial_agreement (d N x p : PTm n) :
    Γ ⊢[PRAAx] innerAgreement (buffer weightBody argumentBody d N x) (germ d N x) p := by
  unfold innerAgreement
  ipra_enter [hu] using [germ,subst_buffer,subst_radiusPoint,subst_unit]
  exact distance_radius_mono_same (unit_positive _) (zero_le one)
    (GaussianRationalPowerDifference.distance_refl_zero _ _ (unit_positive _))

/-- Every node from `M` on has Taylor argument at least `A`, if `A ≤ M`. -/
theorem argument_floor (M K x A : PTm n) (hA : Γ ⊢[PRAAx] le A M) :
    Γ ⊢[PRAAx] argumentFloor argumentBody M K x A := by
  unfold argumentFloor
  ipra_enter [hi] with [hA] using [subst_radiusPoint]
  rw [argument_at]
  exact radius_order _ one _ one (le_refl one) (le_refl one)
    (le_congr (one_mul _).eqSymm (Common.mul_one_right _).eqSymm (le_trans hA (le_add_right _ _)))

/-- The complete disk agreement of one finite continuation step on the generated family. For
free cutoffs `M` and `M+K`, degree `d`, precision `p` and target accuracy `k`, with
`q = inputPrecision 9 (clock 9 k 8)` and `t = q + binaryLength 12 + 1`: if `32t ≤ M`,
`2t ≤ d+1`, `4(d+1) ≤ p` and `q+1 ≤ p`, then for every `v` with `|v| ≤ 1` the Taylor polynomials
of degree `d` of the two windows differ at the point `(4+v)/8` by at most `2^-k`. -/
theorem pilot_disk_agreement (M K d x p k v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one) :
    let Mo := num 3*(two+one)
    let q := inputPrecision Mo (clock Mo k (num 8))
    let t := q+binaryLength (two*(two*(two+one)))+one
    (Γ ⊢[PRAAx] le (num 32*t) M) →
    (Γ ⊢[PRAAx] le (two*t) (succ d)) →
    (Γ ⊢[PRAAx] le (num 4*succ d) p) →
    (Γ ⊢[PRAAx] le (succ q) p) →
    (Γ ⊢[PRAAx] distanceBounded
      (evaluate (buffer weightBody argumentBody d M x)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      (evaluate (buffer weightBody argumentBody d (M+K) x)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k)) := by
  intro Mo q t hM hdeg hpay hprec
  exact disk_agreement_at weightBody argumentBody M K d x (germ d (M+K) x) two p k v
    (weights_positive (M+K) x) (arguments_positive (M+K) x) (buffer_length _ _ _ _ _)
    (germ_canonical d (M+K) x) (germ_cap d (M+K) x) (initial_agreement d (M+K) x p) hv
    (argument_floor M K x _ hM) hdeg hpay hprec

#print axioms pilot_disk_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotInstance
