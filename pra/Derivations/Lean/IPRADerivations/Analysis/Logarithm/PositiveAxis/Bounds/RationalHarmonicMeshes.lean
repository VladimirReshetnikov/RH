import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmComparison
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.Core.IntegerBounds

/-! # Comparing harmonic upper bounds on independent meshes

The reciprocal estimate has no mesh error. Pairing it with an upper
estimate at a different mesh leaves only the first mesh's correction. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open Products (fact)
open GammaEulerMesh (factorial_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare logarithmic bounds with different denominators by
moving both to their product. -/
theorem under_compare_scales {a b c d D E : PTm n} {z w : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] under a b D z) (inv : Γ ⊢[PRAAx] under d c E w)
    (leq : Γ ⊢[PRAAx] le (c*b) (a*d)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat D*w)) (ZT.ofNat E*z) := by
  have both := Common.one_le_mul _ _ hd he
  exact under_compare both
    (change_scale hd both h (b := ZT.ofNat E*z) (by ipra_ring))
    (change_scale he both inv (b := ZT.ofNat D*w) (by ipra_ring)) leq

/-- The upper estimate at mesh M exceeds the one at mesh B by
at most 1/M, with independent factorial horizons L and K. -/
theorem compare_meshes (b M B L K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M) (hB : Γ ⊢[PRAAx] le one B)
    (hl : Γ ⊢[PRAAx] le (M*succ b) L) (hk : Γ ⊢[PRAAx] le (B*succ b) K) :
    Γ ⊢[PRAAx] le (M*harmonicUpper b M L*(B*fact K))
      (M*harmonicUpper b B K*(M*fact L)+(M*fact L)*(B*fact K)) := by
  have cmp := under_compare_scales (Common.one_le_mul _ _ hB (factorial_positive K))
    (factorial_positive L) (under_nat_harmonic hb hB hk)
    (under_reciprocal_harmonic hb hm hl) (le_refl _)
  apply ZT.le_of_ofNat_le
  ipra_zle [harmonicUpper] 𝔞 (M*M)*zsl cmp

#print axioms under_compare_scales
#print axioms compare_meshes

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
