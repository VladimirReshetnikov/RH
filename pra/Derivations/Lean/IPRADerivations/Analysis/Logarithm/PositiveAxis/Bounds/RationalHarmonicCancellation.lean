import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmTest
import IPRADerivations.Foundations.SignedFloor

/-! # A computed common term for two signed logarithmic allowances

Round each harmonic upper bound up at the target scale. If the sum
fits, choosing the common term to make the first allowance tight
leaves the second one within its allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_bounds)
open GammaEulerMesh (factorial_positive)
open Products (fact)
open RationalHarmonicInterval (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D T M : PTm n} {a b : ZT n}

def harmonicCeiling (A B T M : PTm n) :=
  let L := horizon A B M
  zceil (harmonicCap A B M L*ZT.ofNat T) (M*fact L)

ipra_subst harmonicCeiling [RationalHarmonicInterval.subst_horizon,subst_harmonicCap,
  ZT.subst_mul,ZT.subst_ofNat,fact,subst_ap1,LeanProofs.IPRA.Foundations.SignedFloor.subst_zceil]

theorem under_harmonic_ceiling (ht : Γ ⊢[PRAAx] le one T) (hm : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] under A B T (harmonicCeiling A B T M) := by
  let L := horizon A B M
  have h := (zceil_bounds (harmonicCap A B M L*ZT.ofNat T) (M*fact L)
    (Common.one_le_mul _ _ hm (factorial_positive L))).andE₁
  refine under_harmonic_test (M := M) (L := L) ht (.andI ha (.andI hb (.andI hm
    (.andI (le_refl _) ?_))))
  change _ ⊢[PRAAx] zle _ (ZT.ofNat (M*fact L)*harmonicCeiling A B T M) at h
  ipra_zle zsl h

theorem split_ceiling (ht : Γ ⊢[PRAAx] le one T) (hm : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (pay : Γ ⊢[PRAAx] zle (harmonicCeiling A B T M+harmonicCeiling D C T M) (a+b)) :
    let u := harmonicCeiling A B T M-a
    Γ ⊢[PRAAx] under A B T (u+a) ⋏ under D C T (b-u) := by
  dsimp only
  exact .andI (under_weaken ht (under_harmonic_ceiling ht hm ha hb) (by ipra_zle 0))
    (under_weaken ht (under_harmonic_ceiling ht hm hd hc) (by ipra_zle zsl pay))

#print axioms under_harmonic_ceiling
#print axioms split_ceiling

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
