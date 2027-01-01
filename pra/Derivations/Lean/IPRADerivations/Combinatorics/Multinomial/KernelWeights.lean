import IPRADerivations.Combinatorics.Multinomial.Valuation
import IPRADerivations.Foundations.KroneckerDegrees
import IPRADerivations.Core.Chain
import IPRADerivations.Core.LogicTactics

/-! # Dual diagonal weights on monomials of fixed total degree

Index monomials by their exponents after Kronecker substitution in
radix T+1. The two weights vanish outside the support, even at padded
indices with the same first N digits. On the support the multinomial
coefficient times the product of the digit factorials is exactly t!. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (totalDegree substitutedExponent)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (decode subst_decode word)
open MultiIndexFactorial (multiFact subst_multiFact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N e t : PTm n}

def digitSum (T N e : PTm n) := totalDegree (decode (succ T) e N) N

private def key (T N e : PTm n) :=
  pairT (substitutedExponent (decode (succ T) e N) (succ T) N) (digitSum T N e)

def supportBit (T N e t : PTm n) := eqb (key T N e) (pairT e t)

def kernelWeight (T N e t : PTm n) :=
  supportBit T N e t * multinomial (decode (succ T) e N) N

def fockWeight (T N e t : PTm n) :=
  supportBit T N e t * multiFact (decode (succ T) e N) N

ipra_subst digitSum [totalDegree,subst_decode]
ipra_subst key [substitutedExponent,subst_decode,subst_digitSum]
ipra_subst [supportBit,kernelWeight,fockWeight]

theorem digitSum_of_word (h : Γ ⊢[PRAAx] word T N e t) :
    Γ ⊢[PRAAx] digitSum T N e ≐ t := h.andE₂

private theorem word_of_key (h : Γ ⊢[PRAAx] key T N e ≐ pairT e t) :
    Γ ⊢[PRAAx] word T N e t :=
  .andI ((fst_pair _ _).eqSymm.eqTrans h.fstE) ((snd_pair _ _).eqSymm.eqTrans h.sndE)

theorem word_cases (T N e t : PTm n) :
    Γ ⊢[PRAAx] word T N e t ⋎ neg (word T N e t) := by
  ipra_cases eq_or_ne (key T N e) (pairT e t) as [eq,ne]
  · exact .orI₁ (word_of_key eq)
  · exact .orI₂ (.impI (ne.wk.impE (congrPairT Prf.hyp0.andE₁ Prf.hyp0.andE₂)))

theorem support_on (h : Γ ⊢[PRAAx] word T N e t) :
    Γ ⊢[PRAAx] supportBit T N e t ≐ one :=
  eqb_of_eq (congrPairT h.andE₁ h.andE₂)

theorem support_off (h : Γ ⊢[PRAAx] neg (word T N e t)) :
    Γ ⊢[PRAAx] supportBit T N e t ≐ zero :=
  eqb_of_ne (.impI (h.wk.impE (word_of_key Prf.hyp0)))

theorem kernel_on (h : Γ ⊢[PRAAx] word T N e t) :
    Γ ⊢[PRAAx] kernelWeight T N e t ≐ multinomial (decode (succ T) e N) N :=
  (congrMul (support_on h) (.eqRefl _)).eqTrans (one_mul _)

theorem fock_on (h : Γ ⊢[PRAAx] word T N e t) :
    Γ ⊢[PRAAx] fockWeight T N e t ≐ multiFact (decode (succ T) e N) N :=
  (congrMul (support_on h) (.eqRefl _)).eqTrans (one_mul _)

theorem kernel_off (h : Γ ⊢[PRAAx] neg (word T N e t)) :
    Γ ⊢[PRAAx] kernelWeight T N e t ≐ zero := mul_eq_zero_of_left (support_off h)

theorem fock_off (h : Γ ⊢[PRAAx] neg (word T N e t)) :
    Γ ⊢[PRAAx] fockWeight T N e t ≐ zero := mul_eq_zero_of_left (support_off h)

theorem kernel_fock (h : Γ ⊢[PRAAx] word T N e t) :
    Γ ⊢[PRAAx] kernelWeight T N e t * fockWeight T N e t ≐ fact t :=
  ipra_chain [congrMul (kernel_on h) (fock_on h), mul_comm _ _,
    ← (multinomial_exact _ _).andE₂, congrAp2 factF h.andE₂ (.eqRefl _)]

theorem kernel_positive (h : Γ ⊢[PRAAx] word T N e t) :
    Γ ⊢[PRAAx] le one (kernelWeight T N e t) :=
  le_congr (.eqRefl _) (kernel_on h).eqSymm (multinomial_positive _ _)

theorem fock_positive (h : Γ ⊢[PRAAx] word T N e t) :
    Γ ⊢[PRAAx] le one (fockWeight T N e t) :=
  le_congr (.eqRefl _) (fock_on h).eqSymm (multinomial_exact _ _).andE₁

theorem fock_le (T N e t : PTm n) :
    Γ ⊢[PRAAx] le (fockWeight T N e t) (fact t) := by
  ipra_cases word_cases T N e t as [on,off]
  · exact le_congr (one_mul _) (kernel_fock on) (mul_le_mul_right _ (kernel_positive on))
  · exact le_congr (fock_off off).eqSymm (.eqRefl _) (zero_le _)

theorem kernel_le (T N e t : PTm n) :
    Γ ⊢[PRAAx] le (kernelWeight T N e t) (fact t) := by
  ipra_cases word_cases T N e t as [on,off]
  · exact le_congr (Common.mul_one_right _) (kernel_fock on) (mul_le_mul_left _ (fock_positive on))
  · exact le_congr (kernel_off off).eqSymm (.eqRefl _) (zero_le _)

#print axioms subst_digitSum
#print axioms subst_supportBit
#print axioms subst_kernelWeight
#print axioms subst_fockWeight
#print axioms digitSum_of_word
#print axioms word_cases
#print axioms support_on
#print axioms support_off
#print axioms kernel_on
#print axioms fock_on
#print axioms kernel_off
#print axioms fock_off
#print axioms kernel_fock
#print axioms kernel_positive
#print axioms fock_positive
#print axioms fock_le
#print axioms kernel_le

end LeanProofs.IPRA.Combinatorics.Multinomial
