import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.MaximalSquareFactorMobius
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReflectedJacobiBound
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiImprimitiveBound
import IPRADerivations.Core.LogicTactics

/-! The reflected character sum at an odd nonsquare modulus inherits
the squarefree bound with one factor of the maximal square root. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistImprimitiveJacobiBound

open_ipra
open MaximalSquareFactor (kernel squareRoot kernel_nontrivial squarefree_decomposition)
open JacobiSquarefreePeel (squarefree)
open JacobiImprimitiveBound (cofactorCap imprimitive_bound)
open TwistCharacterPowerBound (dyadicExponent dyadic_guards upper_root_square clear_square_factor)
open TwistReflectedJacobiBound (magnitude squarefree_magnitude_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cofactor_bound (d : PTm n) (hd : Γ ⊢[PRAAx] le two d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (free : Γ ⊢[PRAAx] squarefree d) :
    Γ ⊢[PRAAx] cofactorCap d ((dyadicExponent d+two)*(isqrt d+one)) := by
  unfold cofactorCap
  ipra_enter_only with [hd, odd, free] using [squarefree, subst_ap1, subst_ap2]
  simp only [Syn.shift, dyadicExponent, PTm.subst_mul, PTm.subst_add, PTm.subst_pred,
    subst_ap1, subst_ap2, PTm.subst_succ, PTm.subst_zero]
  exact squarefree_magnitude_linear (var 0) (Syn.shift d) hd odd free

/-- The literal reflected Jacobi sum at any positive odd nonsquare
modulus satisfies the bound with the original modulus on the right. -/
theorem nonsquare_magnitude_power (X m k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (odd : Γ ⊢[PRAAx] rem m two ≐ one)
    (nonsquare : Γ ⊢[PRAAx] neg (m ≐ isqrt m*isqrt m))
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (pw (magnitude X m) (two*k))
      (pw (two*succ (two*k)) (two*k)*pw m (succ k)) := by
  let d := kernel m
  let b := squareRoot m
  let j := dyadicExponent d
  let B := isqrt d+one
  ipra_rcases (squarefree_decomposition m hm) as ⟨factor, hd, hb, free⟩
  have hd₂ := kernel_nontrivial m hm nonsquare
  have flip : Γ ⊢[PRAAx] m ≐ (b*b)*d := by
    ipra_rw [factor, mul_comm d (b*b)]
  have oddD := (Mobius.rem_par d).eqSymm.eqTrans (PhiLower.odd_right_factor flip odd)
  have inherited := imprimitive_bound X d b ((j+two)*B) hd hb oddD free
    (cofactor_bound d hd₂ oddD free)
  have bound : Γ ⊢[PRAAx] le (magnitude X m) ((j+two)*(b*B)) := by
    ipra_rw [factor]
    exact le_congr (.eqRefl _) (by ipra_ring) inherited
  exact clear_square_factor (magnitude X m) j B d b m k bound
    (dyadic_guards d (Common.pos_of_one_le hd)).andE₁ (upper_root_square d hd) factor hb hk

#print axioms nonsquare_magnitude_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistImprimitiveJacobiBound
