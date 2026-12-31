import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootLift
import IPRADerivations.DiophantineNumberTheory.SignedRemainders

/-! # The two branches above a divisor of the constant term

A root of X² − X + t that vanishes modulo p forces p to divide t.
Conversely, every iterate vanishes and satisfies the root equation
modulo each divisor of t. The conjugate branch then has residue one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_of_divmod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dvd_of_zero_root {t r p : PTm n} (e : Γ ⊢[PRAAx] rem (r*r+t) p ≐ rem r p)
    (hr : Γ ⊢[PRAAx] dvd p r) : Γ ⊢[PRAAx] dvd p t :=
  dvd_sub_all (dvd_congr (add_comm (r*r) t) (e.eqTrans hr)) (dvd_mul_all r hr)

theorem root_zero_iff (t k p : PTm n) :
    let r := root t k
    Γ ⊢[PRAAx] Fm.iff (dvd p t) ((rem (r*r+t) p ≐ rem r p) ⋏ dvd p r) := by
  intro r
  refine .iffI (.impI ?_) (.impI ?_)
  · have h : dvd p t :: Γ ⊢[PRAAx] dvd p t := Prf.hyp0
    have d := dvd_trans_all h (multiple t k)
    exact .andI ((dvd_add_all (dvd_mul_all r d) h).eqTrans d.eqSymm) d
  · exact dvd_of_zero_root Prf.hyp0.andE₁ Prf.hyp0.andE₂

theorem complement_one {r p : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] dvd p r) :
    Γ ⊢[PRAAx] remainder (ZT.ofNat one - ZT.ofNat r) p ≐ one := by
  refine remainder_of_divmod p one _ (-ZT.ofNat (quo r p)) (le_trans Common.one_le_two hp) ?_ hp
  ipra_lc -natEq (factor_of_dvd hr)

#print axioms dvd_of_zero_root
#print axioms root_zero_iff
#print axioms complement_one

end LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift
