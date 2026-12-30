import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootLift
import IPRADerivations.Core.Integers

/-! # Extra divisibility of the lifted quadratic root

A factor of t survives in the error after k iterations modulo any
divisor of tᵏ. In particular an even t gives one more binary digit
for the error, as well as an even root. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (P t r : PTm n) : ZT n :=
  ⟨quo (r*r+t) P,quo r P⟩

theorem extra_modulus (t k P m : PTm n) (h : Γ ⊢[PRAAx] dvd P (pw t k))
    (hm : Γ ⊢[PRAAx] dvd m t) :
    let r := root t k
    Γ ⊢[PRAAx] dvd m r ⋏ (rem (r*r+t) (P*m) ≐ rem r (P*m)) := by
  have hd := dvd_congr (pw_succ t k).eqSymm (dvd_mul_pair h hm)
  have e := (add_comm (Γ := Γ) (root t k * root t k) t).eqTrans (root_succ t k).eqSymm
  exact .andI (dvd_trans_all hm (multiple t k))
    ((rem_of_eq e).eqTrans (rem_congr_of_dvd hd (consecutive t k)))

theorem corrected (t k P m : PTm n) (h : Γ ⊢[PRAAx] dvd P (pw t k))
    (hm : Γ ⊢[PRAAx] dvd m t) :
    let r := root t k
    Γ ⊢[PRAAx] (r ≐ m*quo r m) ⋏
      ZT.eq (ZT.ofNat r * ZT.ofNat r - ZT.ofNat r + ZT.ofNat t)
        (ZT.ofNat (P*m) * correction (P*m) t r) := by
  have z := extra_modulus t k P m h hm
  refine .andI (factor_of_dvd z.andE₁) ?_
  ipra_lc [correction] natEq (Division.add_mul_eq_of_rem_eq z.andE₂)

theorem extra_modulus_closed :
    let t : PTm 4 := var 0
    let k : PTm 4 := var 1
    let P : PTm 4 := var 2
    let m : PTm 4 := var 3
    let r := root t k
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (dvd P (pw t k) ⋏ dvd m t ⟶ dvd m r ⋏ (rem (r*r+t) (P*m) ≐ rem r (P*m))) :=
  closeUniv 4 (.impI (extra_modulus _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms extra_modulus
#print axioms corrected
#print axioms extra_modulus_closed

end LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift
