import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugePair

/-! # A gain from two complementary discriminants

D is the squared discriminant of the intersection. Dividing by
the squared index I² would recover the discriminant of the first
part. Keep this index on the right instead. Each index is bounded
by the torsion of the opposite part. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D G F T I J τ σ A B K L z e R : PTm n}

def splitBound (D G T z I τ A K : PTm n) :=
  le one K ⋏ le (D*pw (τ*z*T) two*A) (pw I two*(G*K))

ipra_subst splitBound

theorem split_product (it : Γ ⊢[PRAAx] le I σ) (jt : Γ ⊢[PRAAx] le J τ)
    (ht : Γ ⊢[PRAAx] le one τ) (hs : Γ ⊢[PRAAx] le one σ)
    (left : Γ ⊢[PRAAx] splitBound D G T z I τ A K)
    (right : Γ ⊢[PRAAx] splitBound D F T z J σ B L) :
    Γ ⊢[PRAAx] le (pw (D*(z*T*(z*T))) two*(A*B)) (G*F*(K*L)) := by
  apply Common.mul_cancel_le (pw_one_le (Common.one_le_mul _ _ ht hs) two)
  have pair := Common.mul_le_mul left.andE₂ right.andE₂
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) pair) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (G*F*(K*L)) (pw_le_pw two (Common.mul_le_mul it jt)))

theorem gain_of_splitting (it : Γ ⊢[PRAAx] le I σ) (jt : Γ ⊢[PRAAx] le J τ)
    (ht : Γ ⊢[PRAAx] le one τ) (hs : Γ ⊢[PRAAx] le one σ)
    (left : Γ ⊢[PRAAx] splitBound D G T z I τ A K)
    (right : Γ ⊢[PRAAx] splitBound D F T z J σ B L)
    (pairing : Γ ⊢[PRAAx] le (pw e (num 4)*(K*L)) (pw R (num 4)*(A*B))) :
    Γ ⊢[PRAAx] gain D G F T (e*z) R := by
  unfold gain
  apply Common.mul_cancel_le (Common.one_le_mul _ _ left.andE₁ right.andE₁)
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_left (pw (D*(z*T*(z*T))) two) pairing)) ?_
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (pw R (num 4)) (split_product it jt ht hs left right))

#print axioms split_product
#print axioms gain_of_splitting

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
