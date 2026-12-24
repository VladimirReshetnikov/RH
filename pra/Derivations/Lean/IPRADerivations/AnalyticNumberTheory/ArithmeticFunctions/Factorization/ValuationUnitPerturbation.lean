import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationCongruence
import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed

/-! # A signed perturbation at the first nondividing power

At precision p^(v_p(X)+1) the term D X p z disappears. If D X also
vanished, the same divisor would divide both X D and X p and hence X
by Bézout's identity. The base p need only be at least two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_scale)

/-- An explicit signed quotient witnesses divisibility of the magnitude. -/
theorem dvd_zabs_of_multiple {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n} {a w : ZT n}
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat d * w)) :
    Γ ⊢[PRAAx] dvd d (zabs a) :=
  dvd_of_multiple ((zabs_congr (ZT.toZ_eq h)).eqTrans (zabs_scale d w))

#print axioms dvd_zabs_of_multiple

end LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

namespace LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
  (dvd_zabs_of_multiple dvd_zabs_iff_of_dvd_sub)
open Valuation (val val_dvd val_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X D : PTm n}

theorem unit_perturbation_not_dvd (z : ZT n)
    (hp : Γ ⊢[PRAAx] le two p) (hx : Γ ⊢[PRAAx] le one X)
    (hd : Γ ⊢[PRAAx] gcd D p ≐ one) :
    Γ ⊢[PRAAx] neg (dvd (cutoff p X)
      (zabs (ZT.ofNat (D*X) * (ZT.ofNat one - ZT.ofNat p*z)))) := by
  have next : Γ ⊢[PRAAx] dvd (cutoff p X) (X*p) :=
    dvd_congr_left (pw_succ p (val p X)).eqSymm (dvd_mul_pair val_dvd (dvd_refl p))
  have diff : Γ ⊢[PRAAx] dvd (cutoff p X) (zabs (ZT.ofNat (D*X) -
      ZT.ofNat (D*X) * (ZT.ofNat one - ZT.ofNat p*z))) :=
    dvd_trans_all next (dvd_zabs_of_multiple (w := ZT.ofNat D*z) (by ipra_lc))
  have transfer := (dvd_zabs_iff_of_dvd_sub (cutoff_positive p X hp) diff).andE₂
  refine .impI ((val_not_dvd hp (Common.pos_of_one_le hx)).wk.impE ?_)
  exact Gcd.dvd_of_coprime_pair (dvd_congr (mul_comm D X) (transfer.wk.impE .hyp0))
    next.wk hd.wk

theorem unit_perturbation_ne_multiple (z w : ZT n)
    (hp : Γ ⊢[PRAAx] le two p) (hx : Γ ⊢[PRAAx] le one X)
    (hd : Γ ⊢[PRAAx] gcd D p ≐ one) :
    Γ ⊢[PRAAx] neg (ZT.eq (ZT.ofNat (D*X) * (ZT.ofNat one - ZT.ofNat p*z))
      (ZT.ofNat (cutoff p X) * w)) :=
  .impI ((unit_perturbation_not_dvd z hp hx hd).wk.impE (dvd_zabs_of_multiple .hyp0))

#print axioms unit_perturbation_not_dvd
#print axioms unit_perturbation_ne_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence
