import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerReductionProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse

/-! # Transport by a ratio of unit residues

For a conjugating element with cyclotomic residue v/u the scalar
action is (v/u)^e. The two cocycle equations at a single product
therefore imply u^e y = v^e x modulo m. The ratio is only needed
modulo m and the proof also works for m = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr rem_pow_congr)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul dvd_zabs_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m u : PTm n} {r t x y : ZT n}

def ratio (m u v : PTm n) := inverseResidue u m * v
ipra_subst ratio [subst_inverseResidue]

theorem mul_ratio (v : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (uu : Γ ⊢[PRAAx] gcd u m ≐ one) :
    Γ ⊢[PRAAx] rem (u * ratio m u v) m ≐ rem v m := by
  have pos := Common.pos_of_one_le hm
  refine Prf.eqTrans (rem_of_eq ?_) ((rem_mul_right_congr v pos
    (inverse_residue_mul u m pos uu)).eqTrans (rem_of_eq (one_mul v)))
  unfold ratio
  ipra_ring

theorem twist_of_steps (v e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (uu : Γ ⊢[PRAAx] gcd u m ≐ one)
    (left : Γ ⊢[PRAAx] step m (pw (ratio m u v) e) r x t)
    (right : Γ ⊢[PRAAx] step m one y r t) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw u e) * y - ZT.ofNat (pw v e) * x)) := by
  have pos := Common.pos_of_one_le hm
  have eq := (rem_of_eq (pw_mul_bases u (ratio m u v) e).eqSymm).eqTrans
    (rem_pow_congr pos (mul_ratio v hm uu) e)
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add pos
    (dvd_signed_mul m _ (ZT.ofNat (pw u e)) hm (conjugate hm left right))
    (weighted_congruence x eq))
  ipra_lc

#print axioms subst_ratio
#print axioms mul_ratio
#print axioms twist_of_steps

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle
