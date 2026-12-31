import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianDiagonalSigns
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.HalfTurnReadback
import IPRADerivations.DiophantineNumberTheory.SignedBinaryPhase
import IPRADerivations.Foundations.BackwardViability

/-! # The binary sign as an additive character

At denominator 2D a multiple of D gives a whole or half turn.
The same precision suffices for either choice of sign in the
additive character. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterCyclicRootMultiplication (root_at_zero)
open CharacterHalfTurnReadback (halfTurnClock half_turn_near_negative_one)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder binary_phase)
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded qnegative_canonical)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalReciprocal (powerF power_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem binary_root (p D b r s : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] lt b two)
    (hr : Γ ⊢[PRAAx] r ≐ D*b)
    (hp : Γ ⊢[PRAAx] le (halfTurnClock (D*two) s) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p (D*two) r) (phase b) one (unit s) := by
  have h := Common.one_le_mul D two hd Common.one_le_two
  have root {Δ : List (Fm PTm n)} {k : PTm n} (e : Δ ⊢[PRAAx] r ≐ k) :
      Δ ⊢[PRAAx] rootSample p (D*two) r ≐ rootSample p (D*two) k := by
    ipra_rw [e] using [subst_rootSample]
  ipra_rcases bit_of_lt_two hb as even | odd with [h,hd,hr,hp]
  · have e := hr.eqTrans ((congrMul (.eqRefl D) even).eqTrans (mul_zero D))
    have k := (congrAp1 parF even).eqTrans par_zero
    exact distance_congr ((root e).eqTrans (root_at_zero _ _ h)).eqSymm
      ((congrAp2 powerF k (.eqRefl _)).eqTrans (power_zero _)).eqSymm
      (.eqRefl _) (.eqRefl _) (MetricTactics.distance_refl (unit_positive _))
  · have e := hr.eqTrans ((congrMul (.eqRefl D) odd).eqTrans (Common.mul_one_right D))
    have k := (congrAp1 parF odd).eqTrans ((par_succ zero).eqTrans
      ((congrMonus (.eqRefl _) par_zero).eqTrans monus_one_zero))
    exact distance_congr (root e).eqSymm
      ((congrAp2 powerF k (.eqRefl _)).eqTrans (power_one _ (qnegative_canonical _))).eqSymm
      (.eqRefl _) (.eqRefl _) (half_turn_near_negative_one p (D*two) D s h hd
        (lt_congr (Common.mul_one_right _) (.eqRefl _) (Order.mul_lt_mul_left hd (le_refl two))) (by ipra_lc [two]) hp)

def binaryReadback (p D b s : PTm n) (a : ZT n) :=
  let H := D*two
  distanceBounded (rootSample p H (remainder (-a) H)) (phase b) one (unit s) ⋏
    distanceBounded (rootSample p H (remainder a H)) (phase b) one (unit s)

theorem binary_readback (p D b s : PTm n) (a : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] remainder (-a) D ≐ zero)
    (hb : Γ ⊢[PRAAx] quo (remainder (-a) (D*two)) D ≐ b)
    (hp : Γ ⊢[PRAAx] le (halfTurnClock (D*two) s) p) :
    Γ ⊢[PRAAx] binaryReadback p D b s a := by
  have t := binary_phase D b a hd ha hb
  exact .andI (binary_root _ _ _ _ _ hd t.andE₁ t.andE₂.andE₁ hp)
    (binary_root _ _ _ _ _ hd t.andE₁ t.andE₂.andE₂ hp)

#print axioms binary_root
#print axioms binary_readback

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
