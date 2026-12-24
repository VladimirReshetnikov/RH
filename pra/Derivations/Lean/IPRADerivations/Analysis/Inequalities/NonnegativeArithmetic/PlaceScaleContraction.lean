import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScale

/-! # Contraction and inverse bounds at the chosen scale -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.PlaceScale

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K X Y Z R H η : PTm n}

theorem cost (R : PTm n) (e : Γ ⊢[PRAAx] le H K) :
    Γ ⊢[PRAAx] le (two * two * (K * R) * (K * K * R) * H) (R * R * inverseCap K) := by
  ipra_le [inverseCap,cube] 4 * 𝔞 (K * K * K * R * R) * sl e

theorem loss (K X Y R : PTm n) :
    Γ ⊢[PRAAx] le (two * inverseCap K * (two * two * (R * seedCap K X Y) * (K * R) * (K * K * R)))
      (K * R * R * R * lossCap K X Y) := by
  ipra_le [lossCap] 0

private theorem error_le (k : Γ ⊢[PRAAx] le one K)
    (err : Γ ⊢[PRAAx] le (η * seedCap K X Y) (X * Z * Z)) :
    Γ ⊢[PRAAx] le (η * seedCap K X Y) (K * K * Z * (K * K * (X * Z))) := by
  have kk := Common.one_le_mul _ _ k k
  ipra_le sl err + 𝔞 (X * Z * Z) * sl (Common.one_le_mul _ _ kk kk)

theorem away (k : Γ ⊢[PRAAx] le one K) (x : Γ ⊢[PRAAx] le (minimum K) X)
    (err : Γ ⊢[PRAAx] le (η * seedCap K X Y) (X * Z * Z)) :
    Γ ⊢[PRAAx] le (two * inverseCap K * (two * (K * K * Z) * (K * K * (X * Z)) + η * seedCap K X Y))
      (K * (X * Z) * (X * Z)) := by
  ipra_le [rate,cube] 𝔞 (K * X * Z * Z) * sl (rate_le k x) + 2 * 𝔞 (inverseCap K) * sl (error_le k err)

theorem same (k : Γ ⊢[PRAAx] le one K) (x : Γ ⊢[PRAAx] le (minimum K) X)
    (err : Γ ⊢[PRAAx] le (η * seedCap K X Y) (X * Z * Z)) :
    Γ ⊢[PRAAx] le (two * inverseCap K *
      (two * (X * Z * seedCap K X Y) * η + X * Z * η * seedCap K X Y))
      (K * (X * Z) * (X * Z) * (X * Z)) := by
  ipra_le 𝔞 (X * Z) * (sl (away k x err) + 4 * 𝔞 (inverseCap K) * sl (error_le k err))

#print axioms cost
#print axioms loss
#print axioms away
#print axioms same

end LeanProofs.IPRA.Analysis.PlaceScale
