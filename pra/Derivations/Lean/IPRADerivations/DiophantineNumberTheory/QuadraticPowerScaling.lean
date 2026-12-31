import IPRADerivations.Algebra.QuadraticPrincipalMultiple
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerTransport
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerSaturation

/-! # Saturation at two scales

Scaling a column and its modulus by H preserves the test for some
power of β. The search can return different exponents at the two
moduli. Each direction uses the source exponent as a witness at
the target modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (principal_multiple)
open LeanProofs.IPRA.ZB (multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem passes_multiple (f g r s : ZB) (T H K N x y l : PTm n) (η : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] multiple f r N x y (ZT.ofNat H))
    (hi : Γ ⊢[PRAAx] multiple g s N x y (ZT.ofNat H)) :
    Γ ⊢[PRAAx] Fm.iff (passes f g T (H*K) N x η.re η.im l)
      (passes r s T K N y η.re η.im l) := by
  have p := power_multiple f g r s T l N x y _ hr hi
  exact principal_multiple _ _ _ _ _ _ η H K N _ _ hh hk p.andE₁ p.andE₂

theorem return_multiple (f g r s : ZB) (T H K N x y : PTm n) (η : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] multiple f r N x y (ZT.ofNat H))
    (hi : Γ ⊢[PRAAx] multiple g s N x y (ZT.ofNat H)) :
    Γ ⊢[PRAAx] Fm.iff (le one (powerBit f g T (H*K) N x η))
      (le one (powerBit r s T K N y η)) := by
  have a := fun l => passes_multiple f g r s T H K N x y l η hh hk hr hi
  exact .iffI
    (.impI (return_column r s T K N y (returnExponent T (H*K)) η hk.wk ((a _).wk.iffMp Prf.hyp0)))
    (.impI (return_column f g T _ N x (returnExponent T K) η
      (Common.one_le_mul _ _ hh.wk hk.wk) ((a _).wk.iffMpr Prf.hyp0)))

#print axioms passes_multiple
#print axioms return_multiple

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
