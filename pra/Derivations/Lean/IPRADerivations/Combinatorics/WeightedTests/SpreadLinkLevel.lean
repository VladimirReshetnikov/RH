import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkDimensions
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkPowers

/-! The lower endpoint of the auxiliary prime interval, cleared of
roots and denominators. P/Q estimates the product of the m-th powers
of the weights and the normalized discriminant contribution. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def places (ρ f : PTm n) := (two*ρ+one)*f

def level (b M N f ρ P Q : PTm n) :=
  le (pw (pw M (places ρ f)*P) two) (pw N (two*f)*pw b (num 15*f)*pw Q two)

ipra_subst places
ipra_subst level

theorem fourth (b M N k f ρ P Q : PTm n) (e : Γ ⊢[PRAAx] level b M N f ρ P Q) :
    Γ ⊢[PRAAx] le (pw (pw (pw M (places ρ f)*P) k) (num 4))
      (pw (pw (pw N k) f*pw Q k) (num 4)*pw b (num 30*(k*f))) := by
  unfold level at e
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (two*k) e)

theorem unipotent_price (b M k f ρ : PTm n) (hm : Γ ⊢[PRAAx] le M (pw b (num 23))) :
    Γ ⊢[PRAAx] le (pw M (k*f)*unipotent M f ρ k)
      (pw (pw M (places ρ f)) k*pw b (num 23*(ρ*places ρ f))) := by
  unfold unipotent places
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (pw M ((two*ρ+one)*f*k)) (pw_le_pw (ρ*((two*ρ+one)*f)) hm))

#print axioms fourth
#print axioms unipotent_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio
