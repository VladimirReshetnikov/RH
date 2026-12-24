import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationCongruence
import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed

/-! # A signed leading coefficient at the valuation cutoff

The cutoff divides Xp, so adding back the correction DXpz preserves
divisibility. The remaining magnitude is X times D|u|, coprime to p
in its second factor. This argument also works for composite bases. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_add)
open Valuation (val val_dvd val_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X D : PTm n} {u : ZT n}

theorem leading_not_dvd (z : ZT n)
    (hp : Γ ⊢[PRAAx] le two p) (hx : Γ ⊢[PRAAx] le one X)
    (hd : Γ ⊢[PRAAx] gcd D p ≐ one) (hu : Γ ⊢[PRAAx] gcd (zabs u) p ≐ one) :
    Γ ⊢[PRAAx] neg (dvd (cutoff p X)
      (zabs (ZT.ofNat (D*X) * (u - ZT.ofNat p*z)))) := by
  have next : Γ ⊢[PRAAx] dvd (cutoff p X) (X*p) :=
    dvd_congr_left (pw_succ p (val p X)).eqSymm (dvd_mul_pair val_dvd (dvd_refl p))
  have correction : Γ ⊢[PRAAx] dvd (cutoff p X)
      (zabs (ZT.ofNat (X*p) * (ZT.ofNat D*z))) :=
    dvd_congr (zabs_scale _ _).eqSymm (dvd_mul_all _ next)
  have leading : Γ ⊢[PRAAx] zabs (ZT.ofNat (D*X) * u) ≐ X*(D*zabs u) :=
    (zabs_scale _ _).eqTrans (by ipra_ring)
  refine .impI ((val_not_dvd hp (Common.pos_of_one_le hx)).wk.impE ?_)
  refine Gcd.dvd_of_coprime_pair ?_ next.wk (coprime_mul_left hd.wk hu.wk)
  refine dvd_congr ((zabs_congr ?_).eqTrans leading.wk)
    (dvd_zabs_add (cutoff_positive p X hp).wk correction.wk .hyp0)
  ipra_lc

#print axioms leading_not_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence
