import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicDyadic

/-! # Harmonic bounds for a quotient of independent powers

Each endpoint is sampled separately. The factorial horizon only
needs to cover each endpoint and its successor. The reciprocal
estimate introduces no rounding cost. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open GammaEulerMesh (factorial_positive)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b M L : PTm n}

/-- The error of the quotient depends only on the numerator exponent. -/
theorem under_harmonic_powers (u v : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (fa : Γ ⊢[PRAAx] le (M*succ a) L) (fb : Γ ⊢[PRAAx] le (M*succ b) L) :
    Γ ⊢[PRAAx] under (pw a u) (pw b v) (M*fact L)
      (ZT.ofNat u*ZT.ofNat (harmonicUpper a M L) -
        ZT.ofNat v*ZT.ofNat (M*harmonicLogNumerator M b (fact L))) := by
  have hf := factorial_positive (Γ := Γ) L
  have ht := Common.one_le_mul _ _ hm hf
  have lower : Γ ⊢[PRAAx] under one b (M*fact L) (-ZT.ofNat (M*harmonicLogNumerator M b (fact L))) :=
    change_scale hf ht (under_reciprocal_harmonic hb hm fb) (by ipra_lc [harmonicLogNumerator])
  exact under_congr ht ((congrMul (.eqRefl _) (pw_base_one v)).eqTrans (Common.mul_one_right _))
    ((congrMul (pw_base_one u) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _) (by ipra_ring)
    (product ht (power u ht (under_nat_harmonic ha hm fa)) (power v ht lower))

theorem under_harmonic_ratio (hm : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (fa : Γ ⊢[PRAAx] le (M*succ a) L) (fb : Γ ⊢[PRAAx] le (M*succ b) L) :
    Γ ⊢[PRAAx] under a b (M*fact L)
      (ZT.ofNat (harmonicUpper a M L) - ZT.ofNat (M*harmonicLogNumerator M b (fact L))) :=
  under_congr (Common.one_le_mul _ _ hm (factorial_positive L)) (pw_one a) (pw_one b)
    (.eqRefl _) (by ipra_ring) (under_harmonic_powers one one hm ha hb fa fb)

#print axioms under_harmonic_powers
#print axioms under_harmonic_ratio

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
