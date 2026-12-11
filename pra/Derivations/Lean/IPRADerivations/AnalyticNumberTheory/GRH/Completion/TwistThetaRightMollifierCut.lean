import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightOriginGrid
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Removing the first `1/T` from the complete finite right-edge
Mellin sum gives the actual mollifier suffix on the same grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightMollifierCut

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCharacterAmplitudes (rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaRightOriginGrid (gridBody gridData originGrid native_mobius_origin_grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The suffix of the original right-edge grid after its first `H` samples. -/
def mollifierGrid (f phase : PTm 2) (H L N d V j p x z y : PTm n) : PTm n :=
  sum (offB (gridBody f phase)) L (pairT H (gridData N d V j p x z y))

/-- The finite complete grid and the native Möbius suffix differ by the
actual origin sum. The bound is uniform in the later grid length. -/
theorem native_mobius_cut_error (phase : PTm 2) (Q o c s H L N d T p z y : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hN : Γ ⊢[PRAAx] le one N)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (clock : Γ ⊢[PRAAx] le (two*(T*H)*rowError) (unit s))
    (phases : Γ ⊢[PRAAx] unitAmplitudes phase H y) :
    let f := rawMobiusCharacterBody
    let j := thetaParity Q o
    let x := nativeData Q o c s
    Γ ⊢[PRAAx] distanceBounded (originGrid f phase (H+L) N d (T*H) j p x z y)
      (mollifierGrid f phase H L N d (T*H) j p x z y) (num 4) T := by
  intro f j x
  let rows := gridBody f phase
  let args := gridData N d (T*H) j p x z y
  let tail := sum (offB rows) L (pairT H args)
  have cut := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) rows H L args
  have ordered := cut.eqTrans (qadd_commutative (sum rows H args) tail)
  have cancel := (qsub_congr ordered (.eqRefl tail)).eqTrans
    (qadd_sub_cancel tail (sum rows H args) (sum_canonical rows H args))
  exact bound_congr cancel.eqSymm (.eqRefl _) (.eqRefl _)
    (native_mobius_origin_grid phase Q o c s H N d T p z y hQ ho late hN hT hH clock phases)

/-- A finite comparison with the complete reciprocal Mellin product
survives the origin cut with the right-edge budget used by the strip. -/
theorem right_product_bound (completedL full tail gamma T : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (cap : Γ ⊢[PRAAx] bounded completedL (num 4) one)
    (cut : Γ ⊢[PRAAx] distanceBounded full tail (num 4) T)
    (comparison : Γ ⊢[PRAAx] distanceBounded (qmul completedL full) (qmul gamma gamma) (num 9) T) :
    Γ ⊢[PRAAx] distanceBounded (qmul completedL tail) (qmul gamma gamma) (num 25) T := by
  have moved := distance_mul_left (le_refl one) hT cap cut
  have paid := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 4*num 4 ≐ num 16)
    (one_mul T) moved
  have reversed := distance_symmetric _ _ _ _ hT paid
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hT reversed comparison)

#print axioms native_mobius_cut_error
#print axioms right_product_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightMollifierCut
