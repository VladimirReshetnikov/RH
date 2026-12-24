import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-! # Natural scales for separating the peaks of a family of units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.PlaceScale

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K X Y Z R H η : PTm n}

/-- K bounds the normalized evaluation constants and the identity height.
X controls the peak separation. The intended Y is X raised to the number
of places minus two, but only its positivity matters here. -/
def cube (K : PTm n) := K * K * K
def inverseCap (K : PTm n) := two * two * cube K * K
def rate (K : PTm n) := two * (two + one) * cube K * inverseCap K
def minimum (K : PTm n) := two * cube K * rate K + one
def seedCap (K X Y : PTm n) := K * K * X * Y
def mixedCap (K Y : PTm n) := (two + one) * cube K * Y
def lossCap (K X Y : PTm n) := two * two * two * inverseCap K * seedCap K X Y * K * K

theorem cube_pos (k : Γ ⊢[PRAAx] le one K) : Γ ⊢[PRAAx] le one (cube K) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ k k) k

theorem mixed_pos (k : Γ ⊢[PRAAx] le one K) (y : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le one (mixedCap K Y) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le 2) (cube_pos k)) y

theorem minimum_pos (x : Γ ⊢[PRAAx] le (minimum K) X) : Γ ⊢[PRAAx] le one X := by
  ipra_le [minimum] sl x + 2 * 𝔞 (cube K) * 𝔞 (rate K)

theorem rate_le (k : Γ ⊢[PRAAx] le one K) (x : Γ ⊢[PRAAx] le (minimum K) X) :
    Γ ⊢[PRAAx] le (rate K) X := by
  ipra_le [minimum] sl x + (2 * sl (cube_pos k) + 1) * 𝔞 (rate K) + 1

theorem gap (K Y : PTm n) :
    Γ ⊢[PRAAx] le (two * mixedCap K Y * inverseCap K) (rate K * Y) := by
  ipra_le [mixedCap,rate] 0

#print axioms cube_pos
#print axioms mixed_pos
#print axioms minimum_pos
#print axioms rate_le
#print axioms gap

end LeanProofs.IPRA.Analysis.PlaceScale
