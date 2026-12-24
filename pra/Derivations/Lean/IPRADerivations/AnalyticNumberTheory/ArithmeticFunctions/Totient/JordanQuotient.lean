import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.JordanMobius
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.DivisorGram
import IPRADerivations.Foundations.SignedSums

/-! # Jordan totients as signed powers of complementary divisors

On the support of the Möbius coefficient the number of multiples
of d in [0,N) is N/d. Use the same cutoff and divisor order as the
Ramanujan sum, so each trace term can be read before summation. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.JordanTotient

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeMask
  (coefficient subst_coefficient positiveMobius negativeMobius)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
  (mobius coefficient_zero_index coefficient_nondivisor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N d : PTm n}

def quotientBody (side : Bool) (k : ℕ) : PTm 2 :=
  coefficient (mobius side) (var 1) (var 0) * pw (quo (var 1) (var 0)) (num k)

def quotientPart (side : Bool) (k : ℕ) (N : PTm n) :=
  ap2 (sumF (quotientBody side k)) (succ N) N
ipra_subst quotientPart

def quotientRows (k : ℕ) : ZB := ⟨quotientBody true k, quotientBody false k⟩

theorem quotient_at (side : Bool) (k : ℕ) (N d : PTm n) :
    inst2 (quotientBody side k) d N =
      coefficient (mobius side) N d * pw (quo N d) (num k) := by
  simp [quotientBody,inst2,subst_coefficient,pw,quo]

theorem multiples_eq (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (h : Γ ⊢[PRAAx] rem N d ≐ zero) :
    Γ ⊢[PRAAx] multiples N d ≐ quo N d :=
  (Totient.count_multiples hd).eqTrans (Totient.Multiples.quo_exact hd h)

private theorem coefficient_as_body (side : Bool) (N d : PTm n) :
    coefficient (mobius side) N d =
      sg d * eqb (rem N d) zero * inst2 (if side then positive else negative) d N := by
  cases side <;> simp [coefficient,mobius,positiveMobius,negativeMobius,positive,negative,inst2]

theorem quotient_term (side : Bool) (k : ℕ) (N d : PTm n) :
    Γ ⊢[PRAAx] inst2 (quotientBody side k) d N ≐
      term (if side then positive else negative) k N N d := by
  rw [quotient_at]
  unfold term
  rw [← coefficient_as_body]
  ipra_rcases zero_or_succ d as hd | hd
  · have z := coefficient_zero_index side N d hd
    exact (mul_eq_zero_of_left z).eqTrans (mul_eq_zero_of_left z).eqSymm
  ipra_rcases eq_or_ne (rem N d) zero as divides | no with [hd]
  · exact congrMul (.eqRefl _) (congrAp2 powF (.eqRefl _) (multiples_eq hd divides).eqSymm)
  · have z := coefficient_nondivisor side N d no
    exact (mul_eq_zero_of_left z).eqTrans (mul_eq_zero_of_left z).eqSymm

theorem quotient_eq (side : Bool) (k : ℕ) (N : PTm n) :
    Γ ⊢[PRAAx] quotientPart side k N ≐ weighted (if side then positive else negative) k N N := by
  unfold quotientPart weighted
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hd]
  exact (quotient_term side k _ _).eqTrans (divisor_at _ k _ _ _).eqSymm

theorem mobius_power (k : ℕ) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] quotientPart true k N ≐ quotientPart false k N + jordan k N :=
  (quotient_eq true k N).eqTrans ((mobius_jordan k hN).eqTrans
    (congrAdd (quotient_eq false k N).eqSymm (.eqRefl _)))

/-- The signed sum of μ(d) (N/d)^k over positive divisors of N is Jₖ(N). -/
theorem jordan_quotient (k : ℕ) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq ((quotientRows k).sum (succ N) N) (ZT.ofNat (jordan k N)) :=
  (add_zero _).eqTrans ((mobius_power k hN).eqTrans (add_comm _ _))

theorem quotient_at_succ (side : Bool) (k : ℕ) (N d : PTm n) :
    Γ ⊢[PRAAx] inst2 (quotientBody side (k+1)) d N ≐
      Ramanujan.weight true side N d * pw (Ramanujan.period true N d) (num k) := by
  rw [quotient_at]
  exact (congrMul (.eqRefl _) ((pw_succ (quo N d) (num k)).eqTrans (mul_comm _ _))).eqTrans
    (mul_assoc _ _ _).eqSymm

/-- Restrict to a frequency divisible by the complementary divisor.
One power of N/d then gives the Ramanujan contribution at that frequency. -/
theorem frequency_term (side : Bool) (k : ℕ) (N d a : PTm n) :
    Γ ⊢[PRAAx] inst2 (quotientBody side (k+1)) d N * eqb (rem a (quo N d)) zero ≐
      inst2 (Ramanujan.partBody side) d (pairT N a) * pw (quo N d) (num k) := by
  refine (congrMul (quotient_at_succ side k N d) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrMul (Ramanujan.part_at side N a d) (.eqRefl _)).eqSymm)
  simp only [Ramanujan.weight,Ramanujan.period,ite_true,Ramanujan.contribution,Ramanujan.amount]
  ipra_ring

#print axioms multiples_eq
#print axioms quotient_term
#print axioms quotient_eq
#print axioms mobius_power
#print axioms jordan_quotient
#print axioms quotient_at_succ
#print axioms frequency_term

end LeanProofs.IPRA.AnalyticNumberTheory.JordanTotient
