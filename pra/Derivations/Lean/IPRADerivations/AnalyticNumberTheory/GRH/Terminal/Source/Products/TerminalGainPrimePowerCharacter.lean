import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalLocalPrimeGain
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.DiophantineNumberTheory.GcdNormalize
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.CoprimePairs
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! The multiplicity in a local valuation equals the original
quadratic complement at each positive prime power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerCharacter

open_ipra
open LeanProofs.IPRA.Signum (sg_succ)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (gcd_distinct_primes)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimePairs (gcd_self_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem)
open TerminalLocalPrimeGain (multiplicity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_bit_mul (d a b : PTm n) (h : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] eqb (gcd (a*b) d) one ≐ eqb (gcd a d) one*eqb (gcd b d) one :=
  (Common.congrEqb (gcd_rem h (a*b)).eqSymm (.eqRefl one)).eqTrans (qc_prin_bit h)

private theorem negative_period (d a : PTm n) (h : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] inst2 quadM (rem a d) d ≐ inst2 quadM a d := by
  rw [inst2_quadM,inst2_quadM]
  exact congrMul (Common.congrEqb (gcd_rem h a) (.eqRefl one)) (congrMonus (.eqRefl one) (qc_rb_rem a h))

private theorem square_sign (d a : PTm n) (h : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (unit : Γ ⊢[PRAAx] gcd a d ≐ one) :
    Γ ⊢[PRAAx] inst2 quadP (a*a) d ≐ one ⋏ inst2 quadM (a*a) d ≐ zero := by
  have square := qc_rb_of_sq (div_mod_at (x := a) h).andE₂ (rem_mul_rems a a h).eqSymm
  have bit := (unit_bit_mul d a a h).eqTrans
    ((congrMul (eqb_of_eq unit) (eqb_of_eq unit)).eqTrans (one_mul one))
  rw [inst2_quadP,inst2_quadM]
  exact .andI ((congrMul bit square).eqTrans (one_mul one))
    (mul_eq_zero_of_right ((congrMonus (.eqRefl _) square).eqTrans (monus_self one)))

private theorem square_power (p e : PTm n) :
    Γ ⊢[PRAAx] pw p (two*half e) ≐ pw p (half e)*pw p (half e) :=
  (congrAp2 powF (mul_comm _ _) (.eqRefl p)).eqTrans
    ((pw_pow p (half e) two).eqSymm.eqTrans (Common.pw_two (pw p (half e))))

private theorem power_unit (d p e : PTm n)
    (hd : Γ ⊢[PRAAx] le two d) (hp : Γ ⊢[PRAAx] le one p)
    (cop : Γ ⊢[PRAAx] gcd d p ≐ one) : Γ ⊢[PRAAx] gcd (pw p e) d ≐ one :=
  gcd_comm_one (Common.pos_of_one_le (pw_one_le hp e)) (coprime_pow (Common.pos_of_two_le hd) cop e)

private theorem power_negative (d p e : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hp : Γ ⊢[PRAAx] le one p) (cop : Γ ⊢[PRAAx] gcd d p ≐ one) :
    Γ ⊢[PRAAx] inst2 quadM (pw p e) d ≐ inst2 quadM p d*par e := by
  let a := pw p (half e)
  have hD := Common.pos_of_two_le hd.andE₁
  have signs := square_sign d a hD (power_unit d p (half e) hd.andE₁ hp cop)
  refine .orE (par_cases e) ?_ ?_
  · ipra_branch even with [signs]
    have e0 := (half_par e).eqTrans ((congrAdd (.eqRefl _) even).eqTrans (add_zero _))
    have power := (congrAp2 powF e0 (.eqRefl p)).eqTrans (square_power p e)
    exact ((congrInst2 quadM power (.eqRefl d)).eqTrans signs.andE₂).eqTrans
      (mul_eq_zero_of_right even).eqSymm
  · ipra_branch oddIndex with [hd,odd,hD,signs]
    have e1 := (half_par e).eqTrans ((congrAdd (.eqRefl _) oddIndex).eqTrans (succ_eq_add_one _).eqSymm)
    have power := (congrAp2 powF e1 (.eqRefl p)).eqTrans
      ((pw_succ p (two*half e)).eqTrans (congrMul (square_power p e) (.eqRefl p)))
    have mult := (negative_period d (a*a*p) hD).eqSymm.eqTrans
      (qc_quad_mul_atM (p := d) (x := a*a) (y := p) hd odd)
    refine (congrInst2 quadM power (.eqRefl d)).eqTrans (mult.eqTrans ?_)
    ipra_rw [signs.andE₁,signs.andE₂,oddIndex]
    ipra_ring

/-- At positive exponent the local ramification and parity factors
are exactly the natural coefficient (1 − χ_d(p^e)). -/
theorem coefficient (d p e : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) :
    Γ ⊢[PRAAx] multiplicity d p e ≐ monus one (inst2 quadP (pw p e) d)+inst2 quadM (pw p e) d := by
  have sd := Common.pos_of_two_le hd.andE₁
  have se := (Common.congrSg he).eqTrans (sg_succ (pred e))
  refine .orE (eq_or_ne p d) ?_ ?_
  · ipra_branch same with [hd,sd,he,se]
    have matchPrime := eqb_of_eq same
    have primeBit := (Common.congrEqb (congrGcd same (.eqRefl d)) (.eqRefl one)).eqTrans (gcd_self_two hd.andE₁)
    have power := (congrAp2 powF he (.eqRefl p)).eqTrans (pw_succ p (pred e))
    have unit := (Common.congrEqb (congrGcd power (.eqRefl d)) (.eqRefl one)).eqTrans
      ((unit_bit_mul d (pw p (pred e)) p sd).eqTrans (mul_eq_zero_of_right primeBit))
    let Δ := (p ≐ d)::Γ
    have posZero : Δ ⊢[PRAAx] inst2 quadP (pw p e) d ≐ zero := by
      rw [inst2_quadP]
      exact mul_eq_zero_of_left unit
    have negZero : Δ ⊢[PRAAx] inst2 quadM (pw p e) d ≐ zero := by
      rw [inst2_quadM]
      exact mul_eq_zero_of_left unit
    dsimp only [TerminalLocalPrimeGain.multiplicity]
    ipra_rw [se,matchPrime,monus_self,posZero,negZero,monus_zero]
    ipra_ring
  · ipra_branch distinct with [hd,odd,hp,se]
    have cop := gcd_distinct_primes hd hp (Order.ne_symm distinct)
    have primePositive := le_trans Common.one_le_two hp.andE₁
    have unit := eqb_of_eq (power_unit d p e hd.andE₁ primePositive cop)
    have split := (qc_quad_split (pw p e) d).eqTrans unit
    have complement := (congrMonus split.eqSymm (.eqRefl _)).eqTrans (add_monus' _ _)
    have negPower := power_negative d p e hd odd primePositive cop
    have other := eqb_of_ne distinct
    dsimp only [TerminalLocalPrimeGain.multiplicity]
    ipra_rw [se,other,monus_zero,complement,negPower]
    ipra_ring

#print axioms coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerCharacter
