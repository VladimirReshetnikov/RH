import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistImprimitiveJacobiBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistOddPartSquareTest
import IPRADerivations.Foundations.PowerTactics

/-! Bounds for the two outcomes of the computed pair test in the twist
second moment. The nonsquare bound uses the original product on the
right, while the Jacobi denominator remains its odd part. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPairCharacterBounds

open_ipra
open TwistOddPartSquare (oddPart)
open TwistOddPartSquareTest (squarePairBit)
open TwistReflectedJacobiBound (magnitude magnitude_le_length)
open TwistImprimitiveJacobiBound (nonsquare_magnitude_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both branches for the actual square test on a pair of positive indices. -/
theorem pair_bounds (X a b k : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] ((squarePairBit a b ≐ one) ⟶ le (magnitude X (oddPart (a*b))) X) ⋏
      ((squarePairBit a b ≐ zero) ⟶
        le (pw (magnitude X (oddPart (a*b))) (two*k))
          (pw (two*succ (two*k)) (two*k)*pw (a*b) (succ k))) := by
  let d := oddPart (a*b)
  have pos := Common.pos_of_one_le (Common.one_le_mul a b ha hb)
  have odd : Γ ⊢[PRAAx] rem d two ≐ one := PhiLower.two_cofactor_odd pos
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_of_pos
    (DiophantineNumberTheory.Coprime.pos_of_eq_mul pos (Valuation.cof_eq (le_refl two)))
  have cofactorLe : Γ ⊢[PRAAx] le d (a*b) :=
    Division.quo_le_self (Valuation.pw_val_pos (le_refl two))
  refine .andI (.impI (magnitude_le_length X d)) ?_
  ipra_enter [rejected] with [hd, odd, hk, cofactorLe]
  have nonsquare : _ ⊢[PRAAx] neg (d ≐ isqrt d*isqrt d) := Valuation.ne_of_eqb_zero rejected
  refine le_trans (nonsquare_magnitude_power X d k hd odd nonsquare hk) ?_
  exact Common.mul_le_mul (le_refl _) (by ipra_pow_le with [cofactorLe])

#print axioms pair_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPairCharacterBounds
