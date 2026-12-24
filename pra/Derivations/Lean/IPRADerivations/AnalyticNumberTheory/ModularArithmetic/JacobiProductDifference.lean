import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiPowerHits

/-! # Two translations remove the exceptional Jacobi coefficients

Let P be the coefficient array of the product of the Jacobi element
with its integral companion. The differences along g^j and g^(j+1)
kill the two power counts and the constant in the affine identity.
Thus P and the point mass q at one have the same mixed difference.
The equality holds over the integers before choosing a character. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q g j t : PTm n}

def translate (q g j t : PTm n) := rem (pw g j * t) q
ipra_subst translate [rem,pw,subst_ap2]

theorem translate_unit (j : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (ug : Γ ⊢[PRAAx] gcd g q ≐ one) (ut : Γ ⊢[PRAAx] gcd t q ≐ one) :
    Γ ⊢[PRAAx] gcd (translate q g j t) q ≐ one :=
  Euler.cop_rem hq (Euler.cop_mul hq (coprime_pow_left ug j) ut)

theorem translate_comm (g i j t : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] translate q g i (translate q g j t) ≐ translate q g j (translate q g i t) := by
  unfold translate
  refine (Euler.rem_mul_rem hq _ _).eqTrans ((rem_of_eq ?_).eqTrans (Euler.rem_mul_rem hq _ _).eqSymm)
  ipra_ring

theorem product_difference (hq : Γ ⊢[PRAAx] prime q) (hj : Γ ⊢[PRAAx] le one j)
    (ug : Γ ⊢[PRAAx] gcd g q ≐ one) (ut : Γ ⊢[PRAAx] gcd t q ≐ one)
    (small : Γ ⊢[PRAAx] lt t q) :
    let a := translate q g j t
    let b := translate q g (succ j) t
    let c := translate q g j b
    Γ ⊢[PRAAx] productTotal hit q j t + productTotal hit q j c + q * (eqb a one + eqb b one) ≐
      productTotal hit q j a + productTotal hit q j b + q * (eqb t one + eqb c one) := by
  intro a b c
  have bound := hq.andE₁
  have ua := translate_unit j bound ug ut
  have ub := translate_unit (succ j) bound ug ut
  have uc := translate_unit j bound ug ub
  have sa : Γ ⊢[PRAAx] lt a q := Euler.rem_lt bound _
  have sb : Γ ⊢[PRAAx] lt b q := Euler.rem_lt bound _
  have sc : Γ ⊢[PRAAx] lt c q := Euler.rem_lt bound _
  have t0 := product_count hq hj (Common.one_le_of_pos (Euler.pos_of_cop bound ut)) small
  have a0 := product_count hq hj (Common.one_le_of_pos (Euler.pos_of_cop bound ua)) sa
  have b0 := product_count hq hj (Common.one_le_of_pos (Euler.pos_of_cop bound ub)) sb
  have c0 := product_count hq hj (Common.one_le_of_pos (Euler.pos_of_cop bound uc)) sc
  have top : Γ ⊢[PRAAx] powerTotal hit q (succ j) c ≐ powerTotal hit q (succ j) a := by
    refine Prf.eqTrans ?_ (power_hits (succ j) hq ug sa)
    change Γ ⊢[PRAAx] powerTotal hit q (succ j) (translate q g j (translate q g (succ j) t)) ≐
      powerTotal hit q (succ j) (translate q g (succ j) (translate q g j t))
    ipra_congr_app (powerTotal hit) [.eqRefl q,.eqRefl (succ j),translate_comm g j (succ j) t bound]
      using [subst_powerTotal]
  ipra_lc [c,b,a,translate] natEq t0 + natEq c0 - natEq a0 - natEq b0 +
    natEq (power_hits j hq ug small) - natEq (power_hits j hq ug sb) +
    natEq (power_hits (succ j) hq ug small) - natEq top

#print axioms subst_translate
#print axioms translate_unit
#print axioms translate_comm
#print axioms product_difference

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
