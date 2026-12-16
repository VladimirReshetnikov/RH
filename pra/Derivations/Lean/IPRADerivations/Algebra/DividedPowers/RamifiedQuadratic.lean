import IPRADerivations.Algebra.DividedPowers.RamifiedMultiplier
import IPRADerivations.Algebra.DividedPowers.QuadraticActionTransport
import IPRADerivations.Algebra.DividedPowers.TranslatedFrobeniusAction
import IPRADerivations.Algebra.FiniteSeries.EvaluationKernel

/-! # The ramified action from the quadratic packet

Let `p` be an odd prime, `I = p − 1 ≥ 2`, `D = I + I`, `q = p^k`. Over the
quadratic packet `(ℤ/q)[w]/(w² + p)` consider the curve with a scalar
parameter `c₀` and the action of `w` on its translated coordinate, a series
`g₀` with `Y(w t) = g₀(Y)` through a length `d`, `2p² + 2p ≤ d < k`.

Let `b` be the constant coordinate of the coefficient of `g₀` at `p`. Then
(`ramified_quadratic_action`):

* `b` is nonzero modulo `p`;
* in the weighted packet `X^D = p·u` with `u = −1/b²`, the element
  `P = (−b)·X^I` acts on the translated coordinate of the curve with
  parameter `c₀·1` by the image `f` of `g₀`, and the projection of `f` at
  the width `I` vanishes below `p` and has the coefficient `b·1` at `p`.

That is `scalarCurveAction p k D I R S d a P b f`, the first input of the
ramified criterion, with its scalar.

The scalar is found in the weighted packet with unit `−1`, where `X^I` is a
square root of `−p`: the quadratic packet maps into it, the composite with
the projection kills `w`, so the coefficient at `p` of the projected action
is `b·1` (`null_point_image`), and `ramified_leading_product` makes it a
unit. With `b` invertible the packet of the criterion is defined, and the
same argument gives the residue test there (`projected_null_speed_vanish`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_mul_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (base_divides_power primePowerInverse prime_power_inverse)
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [MonicCoefficients] [PackedMonicCoefficients] in
/-- The coefficient at `p` of the projection of an action transported from the quadratic packet
into a packet where the image of `w` projects to zero is the scalar of the constant coordinate. -/
theorem quadratic_projected_coefficient (p q D I R S d P g₀ i : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (homI : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I zero zero (pairT p I))
    (null : Γ ⊢[PRAAx] inst2 projectBody P (pairT p I) ≐ coeffZero p I)
    (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] entry (jetMap projectBody (succ d) (pairT p I)
        (jetMap packedEvalBody (succ d) (packedEvalData q D R S P two) g₀)) i ≐
      coeffScalar p I zero zero (entry (entry g₀ i) zero) :=
  (jet_map_at projectBody (succ d) (pairT p I) _ i hi).eqTrans
    ((congrInst2 projectBody (jet_map_at packedEvalBody (succ d) (packedEvalData q D R S P two) g₀ i hi)
      (.eqRefl _)).eqTrans
      (null_point_image projectBody q D R S p I zero zero (pairT p I) P (entry g₀ i) hq hp homI null))

/-- The scalar curve action of the ramified criterion, with its scalar nonzero modulo `p`, from
the action of `w = √−p` over the quadratic packet. -/
theorem ramified_quadratic_action (p k I S S₀ d c₀ g₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hI : Γ ⊢[PRAAx] le two I) (hIp : Γ ⊢[PRAAx] succ I ≐ p)
    (hd : Γ ⊢[PRAAx] le (p * p + p * p + p + p) d) (hdk : Γ ⊢[PRAAx] lt d k)
    (sym : Γ ⊢[PRAAx] jetRescale (pw p k) two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ (succ d)
        (basis (pw p k) two one)
        (translatedCoordinate p k two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ d
          (coeffScalar (pw p k) two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ c₀)) ≐
      evalJet (pw p k) two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ d (succ d)
        (translatedCoordinate p k two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ d
          (coeffScalar (pw p k) two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ c₀)) g₀) :
    let q := pw p k
    let D := I + I
    let b := entry (entry g₀ p) zero
    let j := primePowerInverse p k b
    let R := weightedRoot q p (pred q * (j * j))
    let P := coeffScale q D (pred q * b) (generatorPower q D R S I)
    let a := coeffScalar q D R S c₀
    let f := jetMap packedEvalBody (succ d) (packedEvalData q D R S P two) g₀
    Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏ scalarCurveAction p k D I R S d a P b f := by
  intro q D b j R P a f
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have hMq := Common.pos_of_one_le qpos
  have hMp := Common.pos_of_one_le pos
  have dvdq := base_divides_power p k h2 hk
  have hI1 := le_trans Common.one_le_two hI
  have hID : Γ ⊢[PRAAx] le I D := le_add_right I I
  have hD1 : Γ ⊢[PRAAx] le one D := le_trans hI1 hID
  have hU0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le pos I
  have p2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ pos pos
  have hpd : Γ ⊢[PRAAx] le (p * p) d :=
    le_trans (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p)) (le_add_right _ p)) hd
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans p2 hpd
  have hpp : Γ ⊢[PRAAx] le p (p * p) := le_congr (Common.mul_one_right p) (.eqRefl _) (mul_le_mul_left p pos)
  have hpd1 : Γ ⊢[PRAAx] le p d := le_trans hpp hpd
  have size : Γ ⊢[PRAAx] le p (succ d) := le_trans hpd1 (le_succ_self d)
  have hpN : Γ ⊢[PRAAx] lt p (succ d) := Common.lt_succ_of_le hpd1
  -- the packet with unit `−1`: the scalar is nonzero
  have one_rem : Γ ⊢[PRAAx] rem (one * one) q ≐ one :=
    (congrAp2 remF (one_mul one) (.eqRefl q)).eqTrans (Division.div_mod_of_lt hMq hq).andE₂
  have m1 := ramified_multiplier p q I S one one h2 hq dvdq hI one_rem
  have hR1 := weighted_root_lt q p D (pred q * (one * one)) qpos hD1
  have real1 := quadratic_action_transport p k S₀ D _ S d _ _ p g₀ hq hD1 hR1 m1.andE₁ m1.andE₂.andE₁ sym
  have prod1 := ramified_leading_product p k D I _ S zero d _ _ _ D hp odd hd hdk hR1 hI hID hU0
    m1.andE₂.andE₂.andE₁ m1.andE₂.andE₂.andE₂.andE₂ m1.andE₁ m1.andE₂.andE₁ real1 m1.andE₂.andE₂.andE₂.andE₁
  have beta1 := quadratic_projected_coefficient p q D I _ S d _ g₀ p pos qpos
    m1.andE₂.andE₂.andE₁ m1.andE₂.andE₂.andE₂.andE₁ hpN
  have predr : Γ ⊢[PRAAx] rem (pred q) p ≐ rem (pred p) p :=
    (pred_power_rem p k h2 hk).eqTrans (Euler.rem_small h2 (Common.pred_lt hMp)).eqSymm
  have invn : Γ ⊢[PRAAx] rem (pred q * pred q) p ≐ one :=
    (rem_mul_congr hMp predr predr).eqTrans (pred_square_rem p h2)
  have hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero) :=
    ramified_scalar_nonzero p I zero (pred q) _ b _ hp hI1 hU0 invn prod1.andE₂.andE₁ beta1
      prod1.andE₂.andE₂
  -- the packet of the criterion
  have inv := prime_power_inverse p k b hp hk hb
  have m := ramified_multiplier p q I S b j h2 hq dvdq hI inv
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := weighted_root_lt q p D (pred q * (j * j)) qpos hD1
  have inc := quadratic_inclusion q S₀ D R S P p hq hD1 hR m.andE₁ m.andE₂.andE₁
  have hpar : Γ ⊢[PRAAx] inst2 packedEvalBody
      (coeffScalar q two (weightedRoot q (pred q) p) S₀ c₀) (packedEvalData q D R S P two) ≐ a :=
    map_scalar_value packedEvalBody q two _ S₀ q D R S _ c₀ qpos qpos inc.andE₁
  have real := quadratic_action_at p k S₀ D R S d _ P p g₀ a hq hD1 hR m.andE₁ m.andE₂.andE₁ sym hpar
  have van := projected_null_speed_vanish p k D I R S zero zero d a P f hp hd1 hdk hD1 hR hI1 hID hU0
    m.andE₂.andE₂.andE₁ m.andE₁ real m.andE₂.andE₂.andE₂.andE₁ size
  have van' := jet_vanish_index p I (succ d) _ p (succ I) hIp.eqSymm van
  have beta := quadratic_projected_coefficient p q D I R S d P g₀ p pos qpos
    m.andE₂.andE₂.andE₁ m.andE₂.andE₂.andE₂.andE₁ hpN
  have lead : Γ ⊢[PRAAx] entry (jetMap projectBody (succ d) (pairT p I) f) (succ I) ≐
      coeffScale p I b (coeffUnit p I zero zero) :=
    (entry_congr (.eqRefl _) hIp).eqTrans beta
  exact .andI hb (.andI real (.impI (.andI van'.wk lead.wk)))

#print axioms quadratic_projected_coefficient
#print axioms ramified_quadratic_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
