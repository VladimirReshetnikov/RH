import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelBaseLaw

/-! Use the strictly positive first factor of 4ᵀ/3ᵀ to sharpen
the geometric tail bound for one signed mode. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open TerminalVacuumJacobiOriginSchedule (lateIndex ceiling lowerDenominator)
open TerminalVacuumJacobiNormalizer (tailClock)
open GaussianEulerDecayMesh (observation)
open GaussianRationalHorner (qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem reserve (c d k : PTm n) :
    Γ ⊢[PRAAx] le (num 16*lowerDenominator c d*pw (num 8) k) (num 3*unit (lateIndex c d k)) := by
  let T := ceiling c d
  let j := quo c (TerminalVacuumJacobiOrigin.timeDenominator d)
  have step : Γ ⊢[PRAAx] unit (lateIndex c d k) ≐ pw (num 4) T*(pw (num 16) k*num 4) := by
    unfold lateIndex unit
    exact (pw_add two _ _).eqTrans (congrMul
      ((pw_pow two two T).eqSymm.eqTrans (congrAp2 powF (.eqRefl T) (pw_numeral 2 2)))
      ((pw_add two _ _).eqTrans (congrMul
        ((pw_pow two (num 4) k).eqSymm.eqTrans (congrAp2 powF (.eqRefl k) (pw_numeral 2 4)))
        (pw_numeral 2 2))))
  have first : Γ ⊢[PRAAx] le (num 4*pw (num 3) T) (num 3*pw (num 4) T) := by
    have inc : Γ ⊢[PRAAx] le (pw (num 3) j) (pw (num 4) j) := pw_le_pw _ (by ipra_le!)
    refine le_congr (congrMul (.eqRefl _) (pw_succ (num 3) j).eqSymm)
      (congrMul (.eqRefl _) (pw_succ (num 4) j).eqSymm) ?_
    ipra_le 12*sl inc
  have last : Γ ⊢[PRAAx] le (pw (num 8) k) (pw (num 16) k) := pw_le_pw _ (by ipra_le!)
  exact le_congr (by unfold T lowerDenominator; ipra_ring)
    ((by ipra_ring : Γ ⊢[PRAAx] num 4*((num 3*pw (num 4) T)*pw (num 16) k) ≐
      num 3*(pw (num 4) T*(pw (num 16) k*num 4))).eqTrans (congrMul (.eqRefl _) step.eqSymm))
    (mul_le_mul_left (num 4) (Common.mul_le_mul first last))

theorem decay (q A D c d k z : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (time : Γ ⊢[PRAAx] le (lateIndex c d k*D) A)
    (clock : Γ ⊢[PRAAx] le (tailClock c d k) (unit q))
    (phase : Γ ⊢[PRAAx] bounded z (num 65) (num 64)) :
    Γ ⊢[PRAAx] bounded (qmul (observation A D q) z)
      one (num 4*lowerDenominator c d*pw (num 8) k) := by
  let U := unit (lateIndex c d k)
  let V := unit q
  let X := lowerDenominator c d*pw (num 8) k
  have hU := unit_positive (Γ := Γ) (lateIndex c d k)
  have hV := unit_positive (Γ := Γ) q
  have hX : Γ ⊢[PRAAx] le one X := Common.one_le_mul _ _
    (GaussianFactorBudget.power_positive _ _ (by ipra_le!)) (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
  have raw := decay_at _ A D q hD time
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_le!
  have h := Common.one_le_mul _ _ hU hV
  have r : Γ ⊢[PRAAx] le (num 16*X) (num 3*U) :=
    le_congr (mul_assoc _ _ _) (.eqRefl _) (reserve _ _ _)
  change Γ ⊢[PRAAx] le (num 32*U) V at clock
  refine bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ h h64)
    (le_congr (.eqRefl _) (by unfold X; ipra_ring) (Common.one_le_mul (num 4) X (by ipra_le!) hX))
    ?_ (bounded_product _ _ _ _ _ _ h h64 raw phase)
  change Γ ⊢[PRAAx] le ((V+two*U)*num 65*(num 4*lowerDenominator c d*pw (num 8) k)) (one*(U*V*num 64))
  have left : Γ ⊢[PRAAx] le ((V+two*U)*num 65*(num 4*X)) (one*(U*V*num 64)) := by
    ipra_le 18*𝔞 V*sl r + 17*𝔞 X*sl clock + 10*𝔞 U*𝔞 V + 11*𝔞 V*𝔞 X + 24*𝔞 U*𝔞 X
  exact le_congr (by unfold X; ipra_ring) (.eqRefl _) left

#print axioms reserve
#print axioms decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakDecay
