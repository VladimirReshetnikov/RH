import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure

/-! Four explicit arithmetic costs for the original refined right-edge comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightCofinalCosts

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open RationalClosure (succ_le_two_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The two observation errors use one raw and Taylor sample precision. -/
def observationCost (D Ct Cr : PTm n) : PTm n := two*D*(Ct+Cr)

/-- The two difference-quotient errors use the same refined mesh. -/
def meshCost (B M : PTm n) : PTm n := M+num 32*(B*B)

/-- The phase and coefficient comparisons use the same dyadic clock. -/
def clockCost (D X B : PTm n) : PTm n :=
  (num 32*D+num 4*(B+num 6))+X*(succ X*(B*sampleCost)+num 9)

private theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] unit a ≐ unit b :=
  congrAp2 powF h (.eqRefl two)

/-- Multiply two bounds and combine their dyadic exponents. -/
theorem mul_unit_bound {x y a b c : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b))
    (e : Γ ⊢[PRAAx] a+b ≐ c) : Γ ⊢[PRAAx] le (x*y) (unit c) :=
  le_congr (.eqRefl _) ((pw_add two a b).eqSymm.eqTrans (unit_congr e)) (Common.mul_le_mul hx hy)

private theorem mul_unit_le (c : PTm n) {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b))
    (e : Γ ⊢[PRAAx] a+b ≐ c) : Γ ⊢[PRAAx] le (x*y) (unit c) :=
  mul_unit_bound hx hy e

private theorem add_unit_up (c d : PTm n) {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b))
    (ha : Γ ⊢[PRAAx] le a c) (hb : Γ ⊢[PRAAx] le b c) (hc : Γ ⊢[PRAAx] le (succ c) d) :
    Γ ⊢[PRAAx] le (x+y) (unit d) :=
  le_trans (le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] unit c+unit c ≐ unit c*two).eqTrans (pw_succ two c).eqSymm)
      (Common.add_le_add (le_trans hx (unit_monotone ha)) (le_trans hy (unit_monotone hb))))
    (unit_monotone hc)

/-- On a dyadic refinement, the exact observation, mesh, clock and
hyperbola terms each fit one quarter of the requested dyadic tolerance. -/
theorem elementary_costs_paid (s L D X B Ct Cr M : PTm n)
    (hs : Γ ⊢[PRAAx] le (s+num 32) L)
    (hDlo : Γ ⊢[PRAAx] le (unit (num 4*L)) D)
    (hDhi : Γ ⊢[PRAAx] le D (unit (num 5*L)))
    (hX : Γ ⊢[PRAAx] le X (unit (num 257*L)))
    (hB : Γ ⊢[PRAAx] le B (num 257*L))
    (hObs : Γ ⊢[PRAAx] le (Ct+Cr) (unit L))
    (hM : Γ ⊢[PRAAx] le M (unit L))
    (hSample : Γ ⊢[PRAAx] le sampleCost (unit L)) :
    Γ ⊢[PRAAx] le (observationCost D Ct Cr*unit (s+two)) (unit (num 8*L)) ⋏
      le (meshCost B M*unit (s+two)) D ⋏
      le (clockCost D X B*unit (s+two)) (unit (num 1024*L)) ⋏
      le (num 867*B*unit (s+two)) (num 256*unit (num 128*L)) := by
  have h32 : Γ ⊢[PRAAx] le (num 32) L := le_trans (le_add_left _ _) hs
  have h1 : Γ ⊢[PRAAx] le one L := by ipra_le sl h32 + 31
  have hL : Γ ⊢[PRAAx] le L (pw two L) := le_trans (le_succ_self L) (succ_le_two_pow L)
  have hTarget : Γ ⊢[PRAAx] le (unit (s+two)) (unit L) := unit_monotone (by ipra_le sl hs + 30)
  have h1024 : Γ ⊢[PRAAx] le (num 1024) (unit L) :=
    le_trans (le_congr (.eqRefl _) (pw_numeral 2 10).eqSymm (le_refl (num 1024))) (unit_monotone (by ipra_le sl h32 + 22))
  have cap (m : PTm n) (hm : Γ ⊢[PRAAx] le m (num 1024)) : Γ ⊢[PRAAx] le m (unit L) := le_trans hm h1024
  have obs : Γ ⊢[PRAAx] le (observationCost D Ct Cr*unit (s+two)) (unit (num 8*L)) :=
    le_congr (by dsimp only [observationCost]; ipra_ring) (.eqRefl _)
      (mul_unit_le (num 8*L) (mul_unit_le (num 7*L) (cap two (by ipra_le 1022))
        (mul_unit_le (num 6*L) hDhi hObs (by ipra_ring)) (by ipra_ring)) hTarget (by ipra_ring))
  have hB9 : Γ ⊢[PRAAx] le B (unit (L+num 9)) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans ((pw_add two L (num 9)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 9))).eqSymm)
      (le_trans hB (by ipra_le 257 * sl hL + 255 * 𝔞 (pw two L)))
  have hB2 : Γ ⊢[PRAAx] le B (unit (num 2*L)) := le_trans hB9 (unit_monotone (by ipra_le sl h32 + 23))
  have stepSquare := mul_unit_le (num 2*L+num 23) (le_congr (.eqRefl _) (pw_numeral 2 5).eqSymm (le_refl (num 32)))
    (mul_unit_le (num 2*L+num 18) hB9 hB9 (by ipra_ring)) (by ipra_ring)
  have bigMesh : Γ ⊢[PRAAx] le (meshCost B M) (unit (num 3*L)) :=
    add_unit_up (num 2*L+num 23) (num 3*L) hM stepSquare (by ipra_le 𝔞 L + 23) (le_refl _) (by ipra_le sl h32 + 8)
  have mesh := le_trans (mul_unit_le (num 4*L) bigMesh hTarget (by ipra_ring)) hDlo
  have hRect : Γ ⊢[PRAAx] le (num 867*B*unit (s+two)) (unit (num 128*L)) := le_trans (mul_unit_le (num 4*L)
      (mul_unit_le (num 3*L) (cap (num 867) (by ipra_le 157)) hB2 (by ipra_ring)) hTarget (by ipra_ring))
    (unit_monotone (by ipra_le 124 * 𝔞 L))
  have rect : Γ ⊢[PRAAx] le (num 867*B*unit (s+two)) (num 256*unit (num 128*L)) := by
    ipra_le sl hRect + 255 * 𝔞 (unit (num 128*L))
  have succX : Γ ⊢[PRAAx] le (succ X) (unit (num 258*L)) :=
    le_congr (succ_eq_add_one X).eqSymm (.eqRefl _)
      (add_unit_up (num 257*L) (num 258*L) hX (GaussianCoefficientNameBounds.unit_positive _) (le_refl _) (zero_le _) (by ipra_le sl h1))
  have row := mul_unit_le (num 261*L) succX (mul_unit_le (num 3*L) hB2 hSample (by ipra_ring)) (by ipra_ring)
  have convolution := mul_unit_le (num 519*L) hX
    (add_unit_up (num 261*L) (num 262*L) row (cap (num 9) (by ipra_le 1015)) (le_refl _) (by ipra_le 260 * 𝔞 L) (by ipra_le sl h1))
    (by ipra_ring)
  have phaseA := mul_unit_le (num 6*L) (cap (num 32) (by ipra_le 992)) hDhi (by ipra_ring)
  have phaseB := mul_unit_le (num 4*L) (cap (num 4) (by ipra_le 1020))
    (add_unit_up (num 2*L) (num 3*L) hB2 (cap (num 6) (by ipra_le 1018)) (le_refl _) (by ipra_le 𝔞 L) (by ipra_le sl h1))
    (by ipra_ring)
  have phase := add_unit_up (num 6*L) (num 7*L) phaseA phaseB (le_refl _) (by ipra_le 2 * 𝔞 L) (by ipra_le sl h1)
  have clockBound : Γ ⊢[PRAAx] le (clockCost D X B) (unit (num 520*L)) :=
    add_unit_up (num 519*L) (num 520*L) phase convolution (by ipra_le 512 * 𝔞 L) (le_refl _) (by ipra_le sl h1)
  have clock : Γ ⊢[PRAAx] le (clockCost D X B*unit (s+two)) (unit (num 1024*L)) :=
    le_trans (mul_unit_le (num 521*L) clockBound hTarget (by ipra_ring)) (unit_monotone (by ipra_le 503 * 𝔞 L))
  exact .andI obs (.andI mesh (.andI clock rect))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightCofinalCosts
