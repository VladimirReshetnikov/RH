import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWords

/-! # A uniform radius for the orbit count

The radius C(t+1) suffices for every positive dimension. A sharper
radius CR can be used whenever the cutoff is bounded by R^d. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {d R t : PTm n}

def orbitCount (E e d D C t : PTm 1) : PTm 1 :=
  wordCount E e d D C t (C * succ t)

theorem cutoff_self (t : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le t (pw (succ t) d) :=
  le_trans (le_succ_self t)
    (le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp (Common.one_le_succ t) hd))

theorem cutoff_scaled (q : PTm n) (ht : Γ ⊢[PRAAx] le t (pw R d)) :
    Γ ⊢[PRAAx] le (pw q d*t) (pw (q*R) d) :=
  le_congr (.eqRefl _) (pw_mul_bases q R d).eqSymm (mul_le_mul_left _ ht)

theorem scaled_radius (C R q : PTm n) :
    Γ ⊢[PRAAx] le (C * (q*R)) (q * (C*R)) :=
  Order.le_of_eq (by ipra_ring)

#print axioms cutoff_self
#print axioms cutoff_scaled
#print axioms scaled_radius

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
