import IPRADerivations.Combinatorics.MultiIndexFactorial

/-! A strict inequality one exponent below the requested power suffices for divisibility. This retains the ceiling in the homogeneous jet estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.MultiIndexFactorial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open Primes (prime)
open Valuation (val pw_pos' val_dvd)
open ValuationMul (p_pos)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multiIndex_dvd (p L A N e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt (totalDegree A N) (pw p L))
    (enough : Γ ⊢[PRAAx] lt (monus p one*(e+N*L)) (totalDegree A N)) :
    Γ ⊢[PRAAx] dvd (pw p (succ e)) (multiFact A N) := by
  have bound := (multiIndex_lower p L A N hp small).andE₂
  have reduced := Order.lt_of_mul_lt_mul_left (lt_of_lt_of_le enough bound)
  have lower : Γ ⊢[PRAAx] le (succ e) (val p (multiFact A N)) := by ipra_le sl reduced
  have pos := p_pos hp.andE₁
  exact dvd_trans' (pw_pos' pos _) (pw_pos' pos _) (pw_dvd_pw pos lower) val_dvd

theorem homogeneous_dvd (p L A N e d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ d)
    (small : Γ ⊢[PRAAx] lt d (pw p L))
    (enough : Γ ⊢[PRAAx] lt (monus p one*(e+N*L)) d) :
    Γ ⊢[PRAAx] dvd (pw p (succ e)) (multiFact A N) :=
  multiIndex_dvd p L A N e hp (lt_congr degree.eqSymm (.eqRefl _) small)
    (lt_congr (.eqRefl _) degree.eqSymm enough)

#print axioms multiIndex_dvd
#print axioms homogeneous_dvd

end LeanProofs.IPRA.Combinatorics.MultiIndexFactorial
