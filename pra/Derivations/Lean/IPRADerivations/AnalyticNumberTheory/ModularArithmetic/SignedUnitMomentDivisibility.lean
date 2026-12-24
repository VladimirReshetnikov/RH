import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitEigenvector
import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed

/-! # Detection by the original moment of a multiplicative array

A unit translate multiplies the original dot product by an integral
value. A failure of divisibility for even one such translate therefore
implies the same failure for the original dot product. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr subst_zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m s : PTm n}

theorem dvd_moment (f y : ZB) (x z : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) (mult : Γ ⊢[PRAAx] multiplicative y N z)
    (h : Γ ⊢[PRAAx] dvd m (zabs (ZB.dot f y N x z))) :
    Γ ⊢[PRAAx] dvd m (zabs ((moments f y).val s (params N x z))) := by
  have eq := (ZT.toZ_eq (moments_at (Γ := Γ) f y N x z s)).trans
    (ZT.toZ_eq (moment_eigen f y x z hn us mult))
  have factor := (zabs_congr eq).eqTrans
    ((LeanProofs.IPRA.IntOrder.zabs_mul _ _).eqTrans (mul_comm _ _))
  exact dvd_congr factor.eqSymm (dvd_mul_all _ h)

theorem not_dvd_dot_of_moment (f y : ZB) (x z : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (mult : Γ ⊢[PRAAx] multiplicative y N z)
    (h : Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift N) ≐ one) ⋏
      neg (dvd (Syn.shift m)
        (zabs ((moments f y).val (var 0) (Syn.shift (params N x z))))))) :
    Γ ⊢[PRAAx] neg (dvd m (zabs (ZB.dot f y N x z))) := by
  ipra_obtain ⟨_hs,us,bad⟩ := h with [hn,mult] using [subst_multiplicative,
    subst_params,↓Gcd.subst_gcd,ZB.subst_dot,ZB.subst_val,subst_zabs,dvd,rem,subst_ap2]
  exact .impI (bad.wk.impE (dvd_moment f y _ _ hn.wk us.wk mult.wk Prf.hyp0))

#print axioms dvd_moment
#print axioms not_dvd_dot_of_moment

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
