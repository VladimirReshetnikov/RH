import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalNaturalLogarithm
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonic

/-! # Finite tests for a logarithm at a specified scale

The dyadic test applies to a coarse allowance. A harmonic sum gives
a signed test even for a negative allowance. The harmonic precision
is independent of the requested scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open GammaEulerMesh (factorial_positive)
open Products (fact)
open PolynomialBisection (zle_refl)
open RationalHarmonicInterval (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B T W M L : PTm n} {z : ZT n}

theorem under_dyadic_ratio (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (size : Γ ⊢[PRAAx] le A (B*pw two W))
    (fee : Γ ⊢[PRAAx] zle (ZT.ofNat (T*W)) z) :
    Γ ⊢[PRAAx] under A B T z := by
  have base := under_dyadic (pw_one_le (Γ := Γ) Common.one_le_two W)
    (le_refl _) (zle_refl (ZT.ofNat W))
  exact under_scaled (le_refl one) ht
    (under_mono (.andI ha hb) base (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) size))
    (by ipra_zle zsl fee)

theorem under_dyadic_scaled (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le one A) (size : Γ ⊢[PRAAx] le A (pw two W))
    (fee : Γ ⊢[PRAAx] zle (ZT.ofNat (T*W)) z) :
    Γ ⊢[PRAAx] under A one T z :=
  under_dyadic_ratio ht ha (le_refl one)
    (le_congr (.eqRefl _) (one_mul (pw two W)).eqSymm size) fee

def harmonicTest (A B T M L : PTm n) (z : ZT n) :=
  le one A ⋏ le one B ⋏ le one M ⋏ le (horizon A B M) L ⋏
    zle (harmonicCap A B M L*ZT.ofNat T) (z*ZT.ofNat (M*fact L))

ipra_subst harmonicTest [RationalHarmonicInterval.subst_horizon,subst_harmonicCap,
  ZT.subst_mul,ZT.subst_ofNat,fact,subst_ap1]

theorem under_harmonic_test (ht : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] harmonicTest A B T M L z) :
    Γ ⊢[PRAAx] under A B T z := by
  unfold harmonicTest at h
  ipra_rcases h as ⟨ha,hb,hm,hl,fee⟩
  exact under_scaled (Common.one_le_mul _ _ hm (factorial_positive L)) ht
    (under_harmonic ha hb hm hl) fee

#print axioms under_dyadic_ratio
#print axioms under_dyadic_scaled
#print axioms under_harmonic_test

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
