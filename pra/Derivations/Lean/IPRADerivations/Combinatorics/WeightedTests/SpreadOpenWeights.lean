import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenPrice
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenPlace

/-! # Normalize the product of the real-place bounds

The squared inverse covolume is c/e. The degree and open-cell factor
at each place are G/H, the weighted frame scale is L/K and the
coordinate count is d. The volume comparison is independent of the
discriminant and the pairing coefficients A and B. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A G B H d K L : PTm 2}
variable {b t k f y c e P M j v W X : PTm n}

def normalization (G H d K L : PTm 2) (y f k b c e P M j v W X : PTm n) :=
  let prod := fun a : PTm 2 => ap2 (prodF a) f y
  le (pw (prod H*pw (prod d) two*pw (prod K) two*(c*P*levelPower M j f k*v)) (num 4))
    (pw b (k*f)*pw (prod G*pw (prod L) two*(e*W*X)) (num 4))

ipra_subst normalization [subst_levelPower]

theorem open_weights
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b)
    (ht : Γ ⊢[PRAAx] le (num 376) t)
    (hk : Γ ⊢[PRAAx] le (num 32000*pw t (num 9)) k)
    (hg : Γ ⊢[PRAAx] le one (ap2 (prodF G) f y))
    (hl : Γ ⊢[PRAAx] le one (ap2 (prodF L) f y))
    (places : Γ ⊢[PRAAx] placeCosts A G B H d K L y f t k b)
    (volume : Γ ⊢[PRAAx] normalization G H d K L y f k b c e P M j v W X) :
    Γ ⊢[PRAAx] le (pw (ap2 (prodF A) f y*c*P*levelPower M j f k*v) two)
      (pw b (k*f)*pw (ap2 (prodF B) f y*e*W*X) two) :=
  le_congr (by ipra_pow_eq) (by ipra_pow_eq) (open_scale hb ht hk hg hl (open_product places) volume)

#print axioms open_weights

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
