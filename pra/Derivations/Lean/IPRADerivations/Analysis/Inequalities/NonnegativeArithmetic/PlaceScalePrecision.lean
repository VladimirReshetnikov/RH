import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScale

/-! # Choose precision after the full product is known -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.PlaceScale

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K X Y Z R H η : PTm n}
variable {t : PTm n}

/-- A precision multiple chosen after the height bound H on the full
product is known. The multiplier t covers linear rounding errors. -/
def precision (K X Y H t : PTm n) := (seedCap K X Y + two * H) * t

theorem precision_pos (k : Γ ⊢[PRAAx] le one K) (x : Γ ⊢[PRAAx] le (minimum K) X)
    (y : Γ ⊢[PRAAx] le one Y) (H : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le one (precision K X Y H t) := by
  have a : Γ ⊢[PRAAx] le one (seedCap K X Y) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ k k) (minimum_pos x)) y
  exact Common.one_le_mul _ _ (by ipra_le sl a + 2 * 𝔞 H) ht

theorem seed_error (err : Γ ⊢[PRAAx] le η (R * t)) (K X Y H : PTm n) :
    Γ ⊢[PRAAx] le (η * seedCap K X Y) (R * precision K X Y H t) := by
  ipra_le [precision] sl err * 𝔞 (seedCap K X Y) + 2 * 𝔞 (R * H * t)

theorem whole_error (err : Γ ⊢[PRAAx] le η (R * t)) (K X Y H : PTm n) :
    Γ ⊢[PRAAx] le (two * η * H) (R * precision K X Y H t) := by
  ipra_le [precision] 2 * sl err * 𝔞 H + 𝔞 (R * seedCap K X Y * t)

theorem raise_error (x : Γ ⊢[PRAAx] le (minimum K) X) (Z : PTm n) :
    Γ ⊢[PRAAx] le (X * Z * Z) (X * Z * (X * Z)) := by
  ipra_le 𝔞 (X * Z * Z) * sl (minimum_pos x)

#print axioms precision_pos
#print axioms seed_error
#print axioms whole_error
#print axioms raise_error

end LeanProofs.IPRA.Analysis.PlaceScale
