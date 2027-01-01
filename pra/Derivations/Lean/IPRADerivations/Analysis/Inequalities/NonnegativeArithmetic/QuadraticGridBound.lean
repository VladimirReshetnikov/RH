import IPRADerivations.Foundations.PowerTactics

/-! # Linear and quadratic counts at a common scale

If there are f blocks of size N then both the number of entries
in one column per block and the number of selected matrix entries
are bounded by f N². An affine cost per selected entry adds only
one power of the base beyond the product of the three bounds. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.QuadraticGridBound

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A J K L x f N a b : PTm n}

theorem affine (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le one L)
    (ha : Γ ⊢[PRAAx] le A K) (hj : Γ ⊢[PRAAx] le J K) :
    Γ ⊢[PRAAx] le (A + two*(two*succ L*J + one)) (num 11*(K*L)) := by
  ipra_le sl ha + 4*𝔞 (succ L)*sl hj + 7*𝔞 K*sl hL + 2*sl hK

theorem power (c : PTm n) (hx : Γ ⊢[PRAAx] le (num 11) x)
    (hf : Γ ⊢[PRAAx] le f (pw x a)) (hn : Γ ⊢[PRAAx] le (N*N) (pw x b))
    (hj : Γ ⊢[PRAAx] le J (f*N*N)) :
    Γ ⊢[PRAAx] le (f*N + two*(two*succ (pw x c)*J + one)) (pw x (succ (a+b+c))) := by
  have pos := le_trans (Common.one_le_succ (num 10)) hx
  have cap : Γ ⊢[PRAAx] le (f*N*N) (pw x (a+b)) :=
    le_congr (mul_assoc _ _ _).eqSymm (pw_add x a b).eqSymm (Common.mul_le_mul hf hn)
  have size : Γ ⊢[PRAAx] le (f*N) (f*N*N) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_left f (le_base_pw (a := N) Common.one_le_two))
  exact le_trans (affine (pw_one_le pos _) (pw_one_le pos c) (le_trans size cap) (le_trans hj cap))
    (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_right _ hx))

#print axioms affine
#print axioms power

end LeanProofs.IPRA.Analysis.QuadraticGridBound
