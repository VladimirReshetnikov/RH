import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelSplitRoot

/-! Arithmetic of the squared level conductor of the original
principal prime windows. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelModulus

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_le_of_le_pw lt_blog_all)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans' eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open PrimeRemainderAdmissibleRanks (fieldExponent field_exponent_binary_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The squared level conductor at the computed near field exponent. -/
def progressionModulus (q d x : PTm n) : PTm n :=
  pw (q*d) (two*(fieldExponent x+num 6))

/-- The original divisibility condition on the twist prime gives
the field discriminant guard modulo eight. -/
theorem twist_residue (q d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) q)
    (divides : Γ ⊢[PRAAx] dvd q (two*(d+one))) :
    Γ ⊢[PRAAx] rem d (num 8) ≐ num 7 := by
  let t := quo (two*(d+one)) (num 16)
  have h16 : Γ ⊢[PRAAx] num 16 ≐ succ (pred (num 16)) := Common.succ_pos (num 15)
  have h8 : Γ ⊢[PRAAx] num 8 ≐ succ (pred (num 8)) := Common.succ_pos (num 7)
  have factored : Γ ⊢[PRAAx] two*(d+one) ≐ num 16*t :=
    eq_of_dvd' h16 (dvd_trans' h16 (Common.pos_of_one_le hq) sixteen divides)
  have e : Γ ⊢[PRAAx] d+one ≐ num 8*t :=
    Common.two_mul_cancel (factored.eqTrans (by ipra_ring))
  have tPos : Γ ⊢[PRAAx] t ≐ succ (pred t) := by
    refine .orE (zero_or_succ t) ?_ Prf.hyp0
    have tz := mul_eq_zero_of_right (a := num 8) (Prf.hyp0 : ((t ≐ zero) :: Γ) ⊢[PRAAx] t ≐ zero)
    exact succ_ne_zero' _ ((succ_eq_add_one d).eqTrans (e.wk.eqTrans tz))
  have h : Γ ⊢[PRAAx] d ≐ num 8*pred t+num 7 := by
    have ht : Γ ⊢[PRAAx] succ d ≐ succ (num 8*pred t+num 7) := by
      refine (succ_eq_add_one d).eqTrans (e.eqTrans ((congrMul (.eqRefl _) tPos).eqTrans ?_))
      ipra_ring
    exact succ_inj ht
  exact (congrAp2 remF h (.eqRefl _)).eqTrans
    ((rem_add_mul h8 (pred t) (num 7)).eqTrans (rem_small h8 (le_refl (num 8))))

/-- The exact progression modulus is positive and retains the
divisor that splits the principal primes. -/
theorem progression_guards (q d x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (four : Γ ⊢[PRAAx] dvd (two*two) q) :
    Γ ⊢[PRAAx] le one (progressionModulus q d x) ⋏ dvd ((two*two)*d) (progressionModulus q d x) := by
  let k := two*(fieldExponent x+num 6)
  let B := q*d
  have hB := Common.one_le_mul q d hq hd
  have hk : Γ ⊢[PRAAx] le one k := Common.one_le_mul _ _ Common.one_le_two
    (le_trans (Common.one_le_succ (num 5)) (le_add_left _ _))
  have hBase : Γ ⊢[PRAAx] (two*two : PTm n) ≐ succ (pred (two*two)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two)
  have hFactor := Common.pos_of_one_le (Common.one_le_mul (two*two) d (Common.one_le_of_pos hBase) hd)
  have e := eq_of_dvd' hBase four
  have factor : Γ ⊢[PRAAx] B ≐ (two*two*d)*quo q (two*two) := by
    refine (congrMul e (.eqRefl d)).eqTrans ?_
    ipra_ring
  have kRead : Γ ⊢[PRAAx] k ≐ succ (pred k) := Common.pos_of_one_le hk
  have pwRead : Γ ⊢[PRAAx] progressionModulus q d x ≐ B*pw B (pred k) :=
    (congrAp2 powF kRead (.eqRefl B)).eqTrans ((pw_succ B (pred k)).eqTrans (mul_comm _ _))
  have final : Γ ⊢[PRAAx] progressionModulus q d x ≐ (two*two*d)*(quo q (two*two)*pw B (pred k)) :=
    pwRead.eqTrans ((congrMul factor (.eqRefl _)).eqTrans (mul_assoc _ _ _))
  exact .andI (pw_one_le hB k) (dvd_of_eq' hFactor final)

/-- Fixed power of the window width, determined by the original
modulus, twist prime, and requested near-scale exponent. -/
def windowPower (q d k : PTm n) : PTm n :=
  succ (blog (q*d))*(num 11*succ k+num 28)

theorem modulus_within_window_power (q d x k j : PTm n)
    (hj : Γ ⊢[PRAAx] le one j)
    (hx : Γ ⊢[PRAAx] le x (pw (pw two j) (succ k))) :
    Γ ⊢[PRAAx] le (progressionModulus q d x) (pw (pw (pw two j) two) (windowPower q d k)) := by
  let b := succ (blog (q*d))
  let C := num 11*succ k+num 28
  let s := fieldExponent x
  have scale := blog_le_of_le_pw (le_congr (.eqRefl x) (pw_pow two j (succ k)) hx)
  have expLe : Γ ⊢[PRAAx] le (s+num 6) (C*j) := by
    have stage := add_le_add_right (num 6) (field_exponent_binary_bound (Γ := Γ) x)
    have top : Γ ⊢[PRAAx] num 11*(j*succ k)+num 28*j ≐ C*j := by
      dsimp only [C]
      ipra_ring
    have base : Γ ⊢[PRAAx] le (num 11*(j*succ k)+num 28) (C*j) :=
      le_congr (.eqRefl _) top (add_le_add_left _ (le_congr (Common.mul_one_right (num 28)) (.eqRefl _)
        (mul_le_mul_left (num 28) hj)))
    have paid := add_le_add_right (num 6) (add_le_add_right (num 22) (mul_le_mul_left (num 11) scale))
    exact le_trans (le_trans stage paid) (le_congr (by ipra_ring) (.eqRefl _) base)
  have big := pw_le_pw (two*(s+num 6)) (le_of_lt (lt_blog_all (Γ := Γ) (q*d)))
  have paid := pw_le_pw_exp (Γ := Γ) Common.one_le_two (mul_le_mul_left b (mul_le_mul_left two expLe))
  have left : Γ ⊢[PRAAx] pw (pw two b) (two*(s+num 6)) ≐ pw two (b*(two*(s+num 6))) := pw_pow _ _ _
  have right : Γ ⊢[PRAAx] pw (pw (pw two j) two) (windowPower q d k) ≐ pw two (b*(two*(C*j))) :=
    (congrAp2 powF (.eqRefl _) (pw_pow two j two)).eqTrans ((pw_pow two (j*two) (windowPower q d k)).eqTrans
      (congrAp2 powF (by unfold windowPower b C; ipra_ring) (.eqRefl _)))
  exact le_trans (le_congr (.eqRefl _) left big) (le_congr (.eqRefl _) right.eqSymm paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelModulus
