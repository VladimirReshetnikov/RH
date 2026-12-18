import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCancellation
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmComparison

/-! # A two-sided bound for the computed harmonic ceiling

Evaluating a fraction and its reciprocal at the same mesh cancels
their two harmonic sums. The remaining uncertainty is two mesh
errors and the rounding of a single signed integer. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zceil_bounds)
open GammaEulerMesh (factorial_positive)
open Products (fact)
open RationalHarmonicInterval (horizon numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D M T K : PTm n} {a : ZT n}

theorem under_reverse_ceiling (ht : Γ ⊢[PRAAx] le one T)
    (hm : Γ ⊢[PRAAx] le one M) (room : Γ ⊢[PRAAx] le (two*T+M) (K*M))
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] under B A T (ZT.ofNat K-harmonicCeiling A B T M) := by
  let L := horizon A B M
  have hd := Common.one_le_mul _ _ hm (factorial_positive L)
  have fit : Γ ⊢[PRAAx] le (horizon B A M) L :=
    le_congr (congrMul (.eqRefl M) (add_comm A B)) (.eqRefl _) (le_refl L)
  have ceil := (zceil_bounds (harmonicCap A B M L*ZT.ofNat T) (M*fact L) hd).andE₂
  change _ ⊢[PRAAx] zle (ZT.ofNat (M*fact L)*harmonicCeiling A B T M+ZT.ofNat one) _ at ceil
  refine under_scaled hd ht (under_harmonic hb ha hm fit) ?_
  have cancel : Γ ⊢[PRAAx] ZT.eq (harmonicCap A B M L+harmonicCap B A M L)
      (ZT.ofNat (two*fact L)) := by
    apply ZT.derive
    simp only [harmonicCap,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
    simp only [RationalHarmonicInterval.numerator,ZT.toZ]
    ipra_simps
    ring
  ipra_zle zsl ceil + 𝔞 (fact L)*sl room + sl (zero_le one) with -𝔞 T*ZT.toZ_eq cancel

theorem harmonic_ceiling_pair (ht : Γ ⊢[PRAAx] le one T)
    (hm : Γ ⊢[PRAAx] le one M) (room : Γ ⊢[PRAAx] le (two*T+M) (K*M))
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] under (A*D) (B*C) T a) :
    Γ ⊢[PRAAx] zle (harmonicCeiling A B T M + harmonicCeiling D C T M)
      (a+ZT.ofNat (two*K)) := by
  have h := product ht (under_reverse_ceiling ht hm room ha hb)
    (under_reverse_ceiling ht hm room hd hc)
  have cost := under_compare ht cap h (le_refl _)
  ipra_zle zsl cost

#print axioms under_reverse_ceiling
#print axioms harmonic_ceiling_pair

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
