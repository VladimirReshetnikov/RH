import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeMultiplicity

/-! Bound each term of the principal gain by two factorial quotients.
The first estimate discards the partner entirely. The second retains
one positive unit of its weight, allowing the quotient to be taken on
the incoming weight instead of the factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLocalPrimeGain (multiplicity row)
open TerminalModelPrimes (kind)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multiplicity_cap (d p e : PTm n) :
    Γ ⊢[PRAAx] le (multiplicity d p e) two := by
  ipra_cases (eq_or_ne (multiplicity d p e) zero) as [off,live]
  · exact le_congr off.eqSymm (.eqRefl _) (zero_le _)
  have which := kind d p e live
  ipra_cases (eq_or_ne p d) as [ram,inert] with [which]
  · simp only [TerminalLocalPrimeGain.multiplicity]
    ipra_rw [eqb_of_eq ram,monus_self]
    ipra_le! with [Common.sg_le_one e]
  ipra_cases which as [bad,odd] with [inert]
  · exact .botE _ (inert.impE bad)
  simp only [TerminalLocalPrimeGain.multiplicity]
  ipra_rw [eqb_of_ne inert,monus_zero,odd.andE₁,odd.andE₂]
  ipra_le! with [Common.sg_le_one e]

theorem row_quotient (d p e Y W F : PTm n) :
    Γ ⊢[PRAAx] le (row d p e Y W F) (two*Y*quo F (pw p e)) :=
  le_congr (.eqRefl _) (by ipra_ring)
    (Common.mul_le_mul (multiplicity_cap d p e) (Common.monus_le_self _ _))

export LeanProofs.IPRA.AnalyticNumberTheory.FactorialExcess (subtract_weight)

theorem row_weight (d p e Y W F : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (row d p e Y W F) (two*F*quo Y (pw p e)) :=
  le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm
    (Common.mul_le_mul (multiplicity_cap d p e) (subtract_weight _ Y W F (pw_one_le hp e) hw))

#print axioms multiplicity_cap
#print axioms row_quotient
#print axioms subtract_weight
#print axioms row_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
