import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinHingeClip
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The same finite prime column and its endpoint primitive, including
an empty active interval and a grid starting after the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinActivePrimitive

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qmul_zero_right)
open PrimeRemainderMellinHinge (paired pairedPrimitive)
open PrimeRemainderMellinHingeClip (hinge_fold_before_activation hinge_fold_at_activation)
open PrimeRemainderMellinHingeFold (hingeFold hinge_against_primitive)
open PrimeRemainderMellinPowerSum (primitiveDiff boundary cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offset (a b m : PTm n) : PTm n := monus (b*m) a
def primitive (p z B m a b N : PTm n) : PTm n :=
  let L := offset a b m
  pairedPrimitive p z B m (a+L) b (monus N L)
def primitiveCost (R B T : PTm n) : PTm n := two*cost R B T+T*(two*(T+one))

private theorem paired_congr (p z B m b : PTm n) {a a' N N' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] pairedPrimitive p z B m a b N ≐ pairedPrimitive p z B m a' b N' := by
  ipra_congr (pairedPrimitive (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7) with
    [.eqRefl p,.eqRefl z,.eqRefl B,.eqRefl m,ha,.eqRefl b,hN] using
    [pairedPrimitive,paired,primitiveDiff,boundary,GaussianEulerPowerIncrement.point]

private theorem primitive_zero (p z B a b : PTm n) :
    Γ ⊢[PRAAx] primitiveDiff p z B a b zero ≐ qzero := by
  let Z := shifted z B
  let q := GaussianEulerPowerIncrement.point p Z B a b
  have node : Γ ⊢[PRAAx] GaussianEulerPowerIncrement.point p Z B (a+zero) b ≐ q := by
    ipra_congr (GaussianEulerPowerIncrement.point (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl p,.eqRefl Z,.eqRefl B,add_zero a,.eqRefl b] using [GaussianEulerPowerIncrement.point,q]
  exact (qmul_congr (.eqRefl _) ((qsub_congr node (.eqRefl q)).eqTrans
    (GaussianCoefficientNormOrder.qsub_self q))).eqTrans (qmul_zero_right _)

private theorem paired_zero (p z B m a b : PTm n) :
    Γ ⊢[PRAAx] pairedPrimitive p z B m a b zero ≐ qzero :=
  (qsub_congr ((qmul_congr (.eqRefl _) (primitive_zero p (shifted z B) B a b)).eqTrans (qmul_zero_right _))
    (primitive_zero p z B a b)).eqTrans (GaussianCoefficientNormOrder.qsub_self _)

/-- A switched column agrees with the primitive from the precise
clipped left endpoint to the original upper cutoff. -/
theorem active_primitive_against_fold (p z R B T m a v N : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (sep : Γ ⊢[PRAAx] separated z B) (sep' : Γ ⊢[PRAAx] separated (shifted z B) B)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hc' : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (shifted z B) B) R B one)
    (hab : Γ ⊢[PRAAx] le (unit v) a)
    (ht : Γ ⊢[PRAAx] le (a+N) (T*unit v))
    (room : Γ ⊢[PRAAx] le (R+one) (unit v))
    (clock : Γ ⊢[PRAAx] le (v+v) p) :
    Γ ⊢[PRAAx] distanceBounded (primitive p z B m a (unit v) N) (hingeFold p z B m a (unit v) N)
      (primitiveCost R B T) (unit v) := by
  let b := unit v
  let L := offset a b m
  let K := monus N L
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have ha := le_trans hb hab
  ipra_rcases le_total a (b*m) as cut | cut with *
  · let Δ := le a (b*m) :: Γ
    have start := eq_add_of_le cut
    ipra_rcases le_total L N as hL | hL with *
    · let Θ := le L N :: Δ
      have hbM : Θ ⊢[PRAAx] le b (b*m) := by ipra_le! with [mul_le_mul_left b hm]
      have endRead : Θ ⊢[PRAAx] b*m+K ≐ a+N :=
        (congrAdd start (.eqRefl K)).eqTrans ((add_assoc a L K).eqTrans (congrAdd (.eqRefl a) (eq_add_of_le hL).eqSymm))
      have hT : Θ ⊢[PRAAx] le (b*m+K) (T*b) := le_congr endRead.eqSymm (.eqRefl _) ht
      have raw := hinge_against_primitive p z R B T m (b*m) v K hm sep sep'
        hc hc' hbM (le_refl _) hT (le_trans room hbM) clock
      have read := hinge_fold_at_activation p z B m a b N hm ha hb cut hL
      exact distance_congr (paired_congr p z B m b start (.eqRefl K)) read.eqSymm (.eqRefl _) (.eqRefl _) raw
    · have left := (paired_congr p z B m b (.eqRefl (a+L)) hL).eqTrans (paired_zero p z B m (a+L) b)
      have right := hinge_fold_before_activation p z B m a b N hm ha hb (by ipra_le! with [start, hL] using [L, offset])
      exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
        (distance_radius_mono_same hb (zero_le _) (distance_refl_zero qzero b hb))
  · have count : _ ⊢[PRAAx] K ≐ N := (congrMonus (.eqRefl N) cut).eqTrans (monus_zero N)
    have start : _ ⊢[PRAAx] a+L ≐ a := (congrAdd (.eqRefl a) cut).eqTrans (add_zero a)
    have raw := hinge_against_primitive p z R B T m a v N hm sep sep' hc hc' hab cut ht (le_trans room hab) clock
    exact distance_congr (paired_congr p z B m b start count).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinActivePrimitive
