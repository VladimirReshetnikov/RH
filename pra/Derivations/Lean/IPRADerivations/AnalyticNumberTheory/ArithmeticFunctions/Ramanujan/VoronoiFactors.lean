import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.BrunElementary
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Conjunction

/-! # Two power factors in the Voronoi bound

Use the product of the two power factors and a positive determinant
factor. Each divides the product, and their combined binary size
fits the same sixth-power bound as the individual estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors

open_ipra
open BrunElementary (succ_le_two_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e c w D : PTm n}

def A (c e : PTm n) := monus (pw c e) one * monus (pw c (succ e)) one

def X (N e D : PTm n) := A (one+N) e * A (one+two*N) e * D

ipra_subst A [pw,subst_ap2]
ipra_subst X [subst_A]

theorem A_bounds (hc : Γ ⊢[PRAAx] le two c) (he : Γ ⊢[PRAAx] le one e)
    (base : Γ ⊢[PRAAx] le c (two*w)) (exp : Γ ⊢[PRAAx] le (succ e) w) :
    Γ ⊢[PRAAx] le one (A c e) ⋏ le (A c e) (pw two (num 4 * pw w two)) := by
  have pos := Common.one_le_monus_of_lt one (pw c e) (le_trans hc (le_base_pw he))
  have more := Common.one_le_monus_of_lt one (pw c (succ e))
    (le_trans hc (le_base_pw (Common.one_le_succ e)))
  refine .andI (Common.one_le_mul _ _ pos more) ?_
  have both := Common.mul_le_mul (Common.monus_le_self (Γ := Γ) (pw c e) one)
    (Common.monus_le_self (pw c (succ e)) one)
  have dyadic := le_trans base (le_trans (le_succ_self _) (succ_le_two_pow _))
  have power := le_congr (.eqRefl _) (pw_pow two (two*w) (e+succ e))
    (pw_le_pw (e+succ e) dyadic)
  have total : Γ ⊢[PRAAx] le (e+succ e) (two*w) := by ipra_le 2*sl exp + 1
  have eq : Γ ⊢[PRAAx] two*w*(two*w) ≐ num 4 * pw w two := by
    refine .eqTrans ?_ (congrMul (.eqRefl (num 4)) (Common.pw_two w).eqSymm)
    ipra_ring
  exact le_trans (le_congr (.eqRefl _) (pw_add c e (succ e)).eqSymm both)
    (le_trans power (pw_le_pw_exp Common.one_le_two
      (le_congr (.eqRefl _) eq (mul_le_mul_left (two*w) total))))

private theorem exponent_room (hw : Γ ⊢[PRAAx] le (num 8) w) :
    Γ ⊢[PRAAx] le (num 4 * pw w two + num 4 * pw w two + num 5 * pw w (num 3))
      (pw w (num 6)) := by
  have pair : Γ ⊢[PRAAx] le (num 4 * pw w two + num 4 * pw w two) (pw w (num 3)) := by
    refine le_congr ?_ (pw_succ w two).eqSymm (mul_le_mul_left (pw w two) hw)
    ipra_ring
  have six : Γ ⊢[PRAAx] le (num 6) w := by ipra_le sl hw + 2
  have pos : Γ ⊢[PRAAx] le one w := by ipra_le sl six + 5
  have fourth := le_congr (.eqRefl _) (pw_succ w (num 3)).eqSymm
    (mul_le_mul_left (pw w (num 3)) six)
  refine le_trans (le_trans ?_ fourth) (pw_le_pw_exp pos (by ipra_le 2))
  ipra_le sl pair

theorem X_bounds (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hD : Γ ⊢[PRAAx] le one D ⋏ le D (pw two (num 5 * pw (N+e+num 3) (num 3)))) :
    Γ ⊢[PRAAx] le one (X N e D) ⋏ le (X N e D) (pw two (pw (N+e+num 3) (num 6))) := by
  let w := N+e+num 3
  have hw : Γ ⊢[PRAAx] le (num 8) w := by ipra_le [w] sl hN + sl he + 2
  have exp : Γ ⊢[PRAAx] le (succ e) w := by ipra_le [w] sl hN + 8
  have base : Γ ⊢[PRAAx] le (one+two*N) (two*w) := by ipra_le [w] 2*𝔞 e + 5
  have a := A_bounds (c := one+N) (by ipra_le sl hN + 5) he
    (le_trans (by ipra_le 𝔞 N) base) exp
  have b := A_bounds (c := one+two*N) (by ipra_le 2*sl hN + 11) he base exp
  refine .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _ a.andE₁ b.andE₁) hD.andE₁) ?_
  let q := num 4 * pw w two
  let d := num 5 * pw w (num 3)
  have prod := Common.mul_le_mul (Common.mul_le_mul a.andE₂ b.andE₂) hD.andE₂
  have eq := (congrMul (pw_add (Γ := Γ) two q q).eqSymm (.eqRefl (pw two d))).eqTrans
    (pw_add two (q+q) d).eqSymm
  exact le_trans (le_congr (.eqRefl _) eq prod) (pw_le_pw_exp Common.one_le_two (exponent_room hw))

theorem dvd_X (N e D : PTm n) :
    Γ ⊢[PRAAx] dvd (A (one+N) e) (X N e D) ⋏ dvd (A (one+two*N) e) (X N e D) ⋏
      dvd D (X N e D) := by
  let a := A (one+N) e
  let b := A (one+two*N) e
  exact ipra_and [
    dvd_mul_all D (dvd_of_multiple (.eqRefl (a*b))),
    dvd_mul_all D (dvd_of_multiple (mul_comm a b)),
    dvd_of_multiple (mul_comm (a*b) D)]

#print axioms A_bounds
#print axioms X_bounds
#print axioms dvd_X

end LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors
