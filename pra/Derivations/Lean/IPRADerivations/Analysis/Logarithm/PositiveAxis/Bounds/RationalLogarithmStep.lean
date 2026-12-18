import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate

/-! # Negative logarithmic bounds from powers of adjacent integers

The harmonic interval for a/(a+1) contains a single negative
summand. Powers of this ratio give finite integer tests for
negative logarithmic prices, with a freely chosen step size. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB S_at_succ)
open GammaEulerMesh (factorial_positive factorial_quotient)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a A B T k : PTm n} {b : ZT n}

theorem under_step (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] under a (succ a) (succ a) (-ZT.ofNat one) := by
  let L := a+succ a
  have fit : Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon a (succ a) one) L :=
    le_congr (one_mul _).eqSymm (.eqRefl _) (le_refl _)
  have cap := under_descending_harmonic ha (le_succ_self _) (le_refl one) fit
  have e : Γ ⊢[PRAAx] S (one*succ a) (fact L) ≐
      S (one*a) (fact L) + quo (fact L) (succ a) :=
    (congrAp2 (sumF hB) (one_mul _) (.eqRefl _)).eqTrans
      ((S_at_succ _ _).eqTrans (congrAdd
        (congrAp2 (sumF hB) (one_mul _).eqSymm (.eqRefl _)) (.eqRefl _)))
  have ed := factorial_quotient (Γ := Γ) (succ a) L (Common.one_le_succ _) (le_add_left _ _)
  refine change_scale (factorial_positive L) (Common.one_le_succ _) cap ?_
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat]
  simp only [RationalHarmonicInterval.numerator,ZT.toZ]
  have hs := natEq e
  have hd := natEq ed
  ipra_simps
  linear_combination - (Groth.ι (Q.mk Γ a)+1)*hs - hd

theorem under_step_power (ha : Γ ⊢[PRAAx] le one a)
    (ht : Γ ⊢[PRAAx] le one T)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (ratio : Γ ⊢[PRAAx] le (A*pw (succ a) k) (B*pw a k))
    (room : Γ ⊢[PRAAx] zle (-ZT.ofNat (k*T)) (b*ZT.ofNat (succ a))) :
    Γ ⊢[PRAAx] under A B T b := by
  have step := power k (Common.one_le_succ _) (under_step ha)
  exact under_scaled (Common.one_le_succ _) ht (under_mono (.andI hA hB) step ratio)
    (by ipra_zle zsl room)

#print axioms under_step
#print axioms under_step_power

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
