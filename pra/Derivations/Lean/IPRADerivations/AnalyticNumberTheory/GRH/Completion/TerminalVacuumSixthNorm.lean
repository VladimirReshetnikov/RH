import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSixthNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumNegativeNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumOrdinary

/-! # Signed norms in the ordinary cyclotomic power basis

The ordinary conductor P has P/6 strictly below φ(P). Thus
the two nonzero positions allowed in each local representative
are genuine basis positions. Its product with the conjugate is
the required sign on the constant coefficient and zero elsewhere,
at each prime-power component of the trace modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumNegativeNorm

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix (normCoefficient sixth_norm)
open LeanProofs.IPRA.DiophantineNumberTheory.BiquadraticNegativeNorm (signedConstant signedLinear)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le num_lt)
open LeanProofs.IPRA.QBody (signature selector)
open ModularArithmetic.PrimePowerCRT (primePart part_positive)
open Primes (prime)
open Totient (phi)
open SpreadNeighborOrdinaryConductor (conductor odd conductor_totient)
open TerminalVacuumOrdinary (conductor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sixth (a b : PTm n) := pw (num 2) a * (pw (num 3) b * num 385)

theorem six_times (a b : PTm n) :
    Γ ⊢[PRAAx] conductor a b ≐ num 6*sixth a b := by
  unfold conductor odd sixth
  refine (congrMul (pw_succ _ a) (congrMul (pw_succ _ b) (.eqRefl _))).eqTrans ?_
  ipra_ring

theorem sixth_lt (a b : PTm n) : Γ ⊢[PRAAx] lt (sixth a b) (phi (conductor a b)) :=
  lt_congr (.eqRefl _) (conductor_totient _ _).eqSymm
    (Order.mul_lt_mul_left (pw_one_le (num_le (a := 1) (b := 2) (by decide)) a)
      (Order.mul_lt_mul_left (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b)
        (num_lt (a := 385) (b := 480) (by decide))))

def signedEntry (f : PTm 2) (a b p K j x i : PTm n) :=
  let k := Valuation.val p K
  let A := signedConstant f (num 2310) p k j x
  let B := signedLinear f (num 2310) p k j x
  QBody.congr (normCoefficient (num 2310) (conductor a b) (sixth a b) i A B)
    (selector ((signature f).val j x) zero i) (primePart p K)

theorem signed_entry (f : PTm 2) (a b p K j x i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i (phi (conductor a b))) :
    Γ ⊢[PRAAx] signedEntry f a b p K j x i :=
  sixth_norm _ _ _ _ _ _ _ _ (part_positive p K hp) (conductor_positive a b)
    (six_times a b) (sixth_lt a b) hi (diagonal_at f p K j x hp)

theorem signed_entry_closed (f : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (prime (var 4) ⟶ lt (var 0) (phi (conductor (var 6) (var 5))) ⟶
      signedEntry f (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) :=
  closeUniv 7 (.impI (.impI (signed_entry f (var 6) (var 5) (var 4) (var 3) (var 2) (var 1)
    (var 0) Prf.hyp1 Prf.hyp0)))

#print axioms six_times
#print axioms sixth_lt
#print axioms signed_entry
#print axioms signed_entry_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumNegativeNorm
