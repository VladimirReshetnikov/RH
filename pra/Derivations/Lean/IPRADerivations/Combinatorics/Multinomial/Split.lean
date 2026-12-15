import IPRADerivations.Combinatorics.Multinomial.Axis

/-! At prime-power degree, a multinomial coefficient is divisible
by p or the chosen coordinate accounts for the entire degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq binom_zero' binom_self')
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open MultiIndexFactorial (multiFact subst_multiFact multiFact_succ)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def concentrated (A N t : PTm n) :=
  lt (lastPositive A N) N ⋏ entry A (lastPositive A N) ≐ t ⋏ multinomial A N ≐ one
ipra_subst concentrated

def alternative (p e A N : PTm n) :=
  totalDegree A N ≐ pw p e ⟶ (dvd p (multinomial A N) ⋎ concentrated A N (pw p e))
ipra_subst alternative [totalDegree,pw,dvd]

private theorem no_empty (p e A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] totalDegree A zero ≐ pw p e) : Γ ⊢[PRAAx] Fm.bot :=
  succ_ne_zero (a := pred (pw p e)) ((Valuation.pw_pos' (ValuationMul.p_pos hp.andE₁) e).eqSymm.eqTrans
    (eq.eqSymm.eqTrans (degree_zero A)))

private theorem advance_split (p e A i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] alternative p e A i)
    (eq : Γ ⊢[PRAAx] totalDegree A (succ i) ≐ pw p e) :
    Γ ⊢[PRAAx] dvd p (multinomial A (succ i)) ⋎ concentrated A (succ i) (pw p e) := by
  have total := (degree_succ A i).eqSymm.eqTrans eq
  ipra_cases (zero_or_succ (entry A i)) as [z,bpos] with [hp,ih,total]
  · have tt := ((congrAdd (.eqRefl _) z).eqTrans (add_zero _)).eqSymm.eqTrans total
    ipra_cases (ih.impE tt) as [div,pure] with [z]
    · exact .orI₁ (dvd_congr (multinomial_skip _ _ z).eqSymm div)
    · refine .orI₂ ?_
      unfold concentrated
      ipra_rw [last_skip _ _ z,multinomial_skip _ _ z] using [subst_entry]
      exact .andI (le_trans pure.andE₁ (le_succ_self _)) pure.andE₂
  · ipra_cases (zero_or_succ (totalDegree A i)) as [empty,pos] with [hp,bpos,total]
    · refine .orI₂ ?_
      unfold concentrated
      have nz := (show _ ⊢[PRAAx] neg (entry A i ≐ zero) from
        Prf.impI (succ_ne_zero (a := pred (entry A i)) (bpos.wk.eqSymm.eqTrans Prf.hyp0)))
      ipra_rw [last_take _ _ nz] using [subst_entry]
      exact .andI (le_refl _) (.andI (((congrAdd empty (.eqRefl _)).eqTrans (zero_add _)).eqSymm.eqTrans total)
        (multinomial_first _ _ empty))
    · have div := binomial_prime_power _ _ _ _ hp (Common.one_le_of_pos pos) (Common.one_le_of_pos bpos) total
      exact .orI₁ (dvd_congr ((multinomial_succ _ _).eqTrans (mul_comm _ _)).eqSymm
        (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_mul' (ValuationMul.p_pos hp.andE₁) _ div))

theorem prime_power_split (p e A N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] alternative p e A N := by
  ipra_induct_upto N (by unfold alternative concentrated; exact ⟨trivial, trivial, lt_QF _ _,trivial,trivial⟩)
    using [subst_alternative]
  · exact .impI (.botE _ (no_empty _ _ _ hp.wk Prf.hyp0))
  · ipra_step [ih,_hi] with [hp] using [Fermat.subst_prime,subst_alternative]
    exact .impI (advance_split _ _ _ _ hp.wk ih.wk Prf.hyp0)

#print axioms prime_power_split

end LeanProofs.IPRA.Combinatorics.Multinomial
