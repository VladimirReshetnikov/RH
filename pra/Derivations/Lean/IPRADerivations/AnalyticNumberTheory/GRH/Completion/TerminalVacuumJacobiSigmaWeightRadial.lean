import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightDecay

/-! Compare the damping at a displaced point with the fixed
half-period damping. Clearing both denominators leaves a single
vertical square in the error, with no dependence on the band height. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightRadial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeCoordinates (radialCorrection)
open TerminalVacuumJacobiGaugeSamples (denominator_positive)
open TerminalVacuumJacobiGaugeTransition (radialGap transition)
open TerminalVacuumJacobiSigmaWeightDecay (small_square observed cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "den" => TerminalVacuumJacobiGaugeSamples.denominator

private theorem clear (m H U c e d y : PTm n)
    (scale : Γ ⊢[PRAAx] le c ((two*d)*e))
    (square : Γ ⊢[PRAAx] le (U*(y*y)) (m*m)) :
    let A := c*(num 4*monus ((m*H)*(m*H)) (y*y))
    let B := den (two*m) e
    let C := c*radialGap zero (one*H)
    let D := den (two*one) e
    Γ ⊢[PRAAx] le (U*(A*D)) (U*(C*B)+d*B*D) ⋏ le (U*(C*B)) (U*(A*D)+d*B*D) := by
  intro A B C D
  have hg : Γ ⊢[PRAAx] radialGap zero (one*H) ≐ num 4*(H*H) := by
    unfold radialGap
    refine congrMul (.eqRefl _) ?_
    exact (congrMonus (congrMul (one_mul _) (one_mul _)) (zero_mul _)).eqTrans (monus_zero _)
  dsimp only [A,B,C,D,TerminalVacuumJacobiGaugeSamples.denominator]
  ipra_rw [hg]
  refine .andI ?_ ?_
  · have h := Common.monus_le_self (Γ := Γ) ((m*H)*(m*H)) (y*y)
    ipra_le 64*𝔞 U*𝔞 c*𝔞 e*sl h+256*𝔞 d*𝔞 e^2*𝔞 m^2
  · have h := Common.le_add_monus (Γ := Γ) ((m*H)*(m*H)) (y*y)
    ipra_le 64*𝔞 U*𝔞 c*𝔞 e*sl h+64*𝔞 c*𝔞 e*sl square+
      64*𝔞 e*𝔞 m^2*sl scale+128*𝔞 d*𝔞 e^2*𝔞 m^2

theorem radial_close (m d H t p : PTm n) (v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (small : Γ ⊢[PRAAx] le (unit t*zabs v) m) (hp : Γ ⊢[PRAAx] le t p) :
    let c := numerator d p
    let e := denominator p
    Γ ⊢[PRAAx] distanceBounded (observation (c*radialCorrection (m*H) v) (den (two*m) e) p)
      (transition p (two*one) c e zero (one*H)) (cost d) (unit t) := by
  intro c e
  have co := coefficient_range d p hd
  have he := co.andE₁
  have h := clear m H (unit t) c e d (zabs v) co.andE₂.andE₂
    (small_square _ _ _ small (unit_positive t))
  exact observed p t _ _ _ _ d hp
    (denominator_positive _ _ (Common.one_le_mul _ _ Common.one_le_two hm) he)
    (denominator_positive _ _ (Common.one_le_mul _ _ Common.one_le_two (le_refl _)) he) h.andE₁ h.andE₂

#print axioms radial_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightRadial
