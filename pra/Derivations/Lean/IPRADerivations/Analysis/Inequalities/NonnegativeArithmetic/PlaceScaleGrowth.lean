import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScale

/-! # Peak growth and mixed products at the chosen scale -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.PlaceScale

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K X Y Z R H η : PTm n}

theorem floor (R Y : PTm n) (x : Γ ⊢[PRAAx] le (minimum K) X)
    (e : Γ ⊢[PRAAx] le H K) :
    Γ ⊢[PRAAx] le (K * K * R * (rate K * Y) * H) (R * X * Y) := by
  ipra_le [minimum,cube] 𝔞 (R * Y) * (sl x + 1 + 𝔞 (K * K * rate K) * (𝔞 K + sl e))

theorem gain (x : Γ ⊢[PRAAx] le (minimum K) X) (y : Γ ⊢[PRAAx] le one Y)
    (err : Γ ⊢[PRAAx] le (η * seedCap K X Y) (R * R)) :
    Γ ⊢[PRAAx] le (two * (K * R) * (K * K * R) * (rate K * Y) + η * seedCap K X Y)
      (R * X * Y * R) := by
  ipra_le [minimum,cube] 𝔞 (R * R) * (𝔞 Y * sl x + sl y) + sl err

theorem mixed (k : Γ ⊢[PRAAx] le one K)
    (err : Γ ⊢[PRAAx] le (η * seedCap K X Y) (X * Z * Z)) :
    Γ ⊢[PRAAx] le (two * (X * Z * seedCap K X Y) * (K * K * Z) + η * seedCap K X Y * seedCap K X Y)
      (K * (X * Z) * (X * Z) * mixedCap K Y) := by
  have kk := Common.one_le_mul _ _ k k
  ipra_le [mixedCap,cube,seedCap] 𝔞 (seedCap K X Y) * (sl err + 𝔞 (X * Z * Z) * sl kk)

#print axioms floor
#print axioms gain
#print axioms mixed

end LeanProofs.IPRA.Analysis.PlaceScale
