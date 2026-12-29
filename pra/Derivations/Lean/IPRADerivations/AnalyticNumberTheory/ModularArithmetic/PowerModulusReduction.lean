import IPRADerivations.Core.CommonLemmas

/-! # Descending a prescribed residue through a power divisor

If c^a divides B then B^k retains every modulus c^e with e ≤ ak.
A residue already below the smaller modulus is unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PowerModulusReduction

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {c a B e k u t : PTm n}

theorem divides (base : Γ ⊢[PRAAx] dvd (pw c a) B) (size : Γ ⊢[PRAAx] le e (a*k)) :
    Γ ⊢[PRAAx] dvd (pw c e) (pw B k) :=
  dvd_trans_all (Common.pw_dvd_of_le c size)
    (dvd_congr_left (pw_pow c a k) (Common.pw_dvd_of_dvd k base))

theorem residue (base : Γ ⊢[PRAAx] dvd (pw c a) B) (size : Γ ⊢[PRAAx] le e (a*k))
    (small : Γ ⊢[PRAAx] lt t (pw c e)) (read : Γ ⊢[PRAAx] rem u (pw B k) ≐ t) :
    Γ ⊢[PRAAx] rem u (pw c e) ≐ t := by
  have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le t) small)
  exact (rem_rem_of_dvd (divides base size)).eqSymm.eqTrans
    ((rem_of_eq read).eqTrans (Division.div_mod_of_lt pos small).andE₂)

#print axioms residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PowerModulusReduction
