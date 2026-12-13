import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree

/-! Kronecker substitution in the lifted algebra. Decoding a degree
and evaluating the product of powers places its coefficient exactly
at the coordinate indexed by the degree times the common Frobenius power. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kroneckerProduct (p F S H J b A N : PTm n) :=
  monomialPowers kroneckerBody p F S H A (pairT (pw p J) b) N
ipra_subst kroneckerProduct [subst_monomialPowers]

def degreeProduct (p F S H J b N j : PTm n) :=
  kroneckerProduct p F S H J b (degreeCounts b j N) N
ipra_subst degreeProduct [subst_kroneckerProduct,subst_degreeCounts]

theorem kronecker_factor (p F S H J b A i : PTm n) :
    Γ ⊢[PRAAx] inst2 (powersBody kroneckerBody) i (powersData p F S H A (pairT (pw p J) b)) ≐
      liftPower p F S H (coordinateVector F (kroneckerWeight p J b i)) (entry A i) := by
  refine (powers_body_at kroneckerBody p F S H A _ i).eqTrans ?_
  have e := monomial_congr F (kronecker_weight_at (Γ := Γ) p J b i)
  ipra_rw [e] using [subst_liftPower]

theorem kronecker_product (p F S H J b A N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (low : Γ ⊢[PRAAx] lt (kroneckerExponent p J b A N) F) :
    Γ ⊢[PRAAx] kroneckerProduct p F S H J b A N ≐ coordinateVector F (kroneckerExponent p J b A N) :=
  monomial_powers kroneckerBody p F S H A _ N hp low

theorem degree_product (p F S H J b N j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hF : Γ ⊢[PRAAx] le (pw p J * pw b N) F) :
    Γ ⊢[PRAAx] degreeProduct p F S H J b N j ≐ coordinateVector F (pw p J*j) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have low := lt_of_lt_of_le (kronecker_lt p J b _ N pos (degree_digit_range b N j hb)) hF
  exact (kronecker_product p F S H J b _ N hp low).eqTrans
    (monomial_congr F (degree_exponent p J b N j hb hj))

theorem degree_scale_at (p F S H J b N j c l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hF : Γ ⊢[PRAAx] le (pw p J * pw b N) F)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (scalarVector (pw p (succ H)) F c (degreeProduct p F S H J b N j)) l ≐
      rem (c * eqb l (pw p J*j)) (pw p (succ H)) := by
  ipra_rw [degree_product p F S H J b N j hp hb hj hF] using [subst_scalarVector,subst_entry]
  exact (scalar_vector_at _ _ _ _ _ hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (coordinate_vector_at _ _ _ hl)) (.eqRefl _))

#print axioms kronecker_factor
#print axioms kronecker_product
#print axioms degree_product
#print axioms degree_scale_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
