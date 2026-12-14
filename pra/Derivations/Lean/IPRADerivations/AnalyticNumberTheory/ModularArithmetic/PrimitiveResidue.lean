import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderExponent
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerSeparation
import IPRADerivations.Core.OrderTactics

/-! # A primitive residue computed for every prime

If m is the maximal order, then x^(m+1) and x agree on all residues,
including zero. Separation of power functions forces p ≤ m+1.
Fermat's theorem gives the reverse bound. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primitiveSeed (p : PTm n) := maximalUnit p

@[simp] theorem subst_primitiveSeed {m : ℕ} (σ : Fin n → PTm m) (p : PTm n) :
    Syn.subst σ (primitiveSeed p) = primitiveSeed (Syn.subst σ p) :=
  subst_maximalUnit σ p

theorem primitive_seed_unit (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (primitiveSeed p) p ⋏ neg (dvd p (primitiveSeed p)) := by
  have spec := maximal_unit_spec p hp.andE₁
  have pos := Euler.pos_of_cop hp.andE₁ spec.andE₂
  exact .andI spec.andE₁ (.impI (le_lt_absurd _
    (dvd_le' (prime_eq_succ_pred hp).wk .hyp0 pos.wk) spec.andE₁.wk))

theorem maximal_power_identity (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] lt x p) :
    Γ ⊢[PRAAx] rem (pw x (succ (ord (primitiveSeed p) p))) p ≐ rem x p := by
  refine (congrAp2 remF (pw_succ _ _) (.eqRefl _)).eqTrans ?_
  ipra_cases (zero_or_succ x) as [z,pos] with [hp,hx]
  · exact congrAp2 remF ((mul_eq_zero_of_right z).eqTrans z.eqSymm) (.eqRefl _)
  · have nonzero := Order.ne_symm (Common.ne_of_lt (Common.one_le_of_pos pos))
    have nd : _ ⊢[PRAAx] neg (dvd p x) :=
      .impI (nonzero.wk.impE ((Euler.rem_small hp.andE₁ hx).wk.eqSymm.eqTrans .hyp0))
    have cop := Euler.cop_comm' hp.andE₁ (gcd_prime hp nd)
    have hit := maximal_unit_exponent p x hp.andE₁ cop
    refine (rem_mul_congr2 (prime_eq_succ_pred hp)
      (hit.eqTrans (Euler.rem_small hp.andE₁ hp.andE₁).eqSymm) (.eqRefl _)).eqTrans ?_
    exact congrAp2 remF (one_mul _) (.eqRefl _)

theorem primitive_seed_order (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ord (primitiveSeed p) p ≐ pred p := by
  have pos := prime_eq_succ_pred hp
  have cop := (maximal_unit_spec p hp.andE₁).andE₂
  refine le_antisymm ?_ ?_
  · have bound := Common.le_of_lt_succ (le_congr (.eqRefl two) pos hp.andE₁)
    exact dvd_le' (Common.succ_pos _)
      (order_dvd_of_pow cop pos (RSA.fermat_unit_at hp (primitive_seed_unit p hp).andE₂))
      (Common.pos_of_one_le bound)
  · apply Common.le_of_lt_succ
    refine le_congr pos (.eqRefl _) (power_separation p _ hp
      (Common.succ_le_succ (Common.one_le_succ _)) ?_)
    ipra_enter [hx] with [hp] using [subst_ord,subst_primitiveSeed,Fermat.subst_prime]
    exact maximal_power_identity _ _ hp hx

theorem primitive_seed (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] neg (dvd p (primitiveSeed p)) ⋏
      Fm.all (lt (var 0) (Syn.shift (pred (pw p one))) ⟶ neg (var 0 ≐ zero) ⟶
        neg (rem (pw (Syn.shift (primitiveSeed p)) (var 0)) (Syn.shift p) ≐ one)) := by
  refine .andI (primitive_seed_unit p hp).andE₂ ?_
  ipra_enter [hi,ne,hit] with [hp] using [subst_primitiveSeed,pw,Fermat.subst_prime]
  have order := (primitive_seed_order _ hp).eqTrans (congrPred (pw_one _).eqSymm)
  have cop := (maximal_unit_spec _ hp.andE₁).andE₂
  have div := order_dvd_of_pow cop (prime_eq_succ_pred hp)
    (hit.eqTrans (Euler.rem_small hp.andE₁ hp.andE₁).eqSymm)
  have bound := dvd_le' (Common.succ_pos _) div (Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero ne))
  exact le_lt_absurd _ (le_congr order (.eqRefl _) bound) hi

#print axioms subst_primitiveSeed
#print axioms primitive_seed_unit
#print axioms maximal_power_identity
#print axioms primitive_seed_order
#print axioms primitive_seed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
