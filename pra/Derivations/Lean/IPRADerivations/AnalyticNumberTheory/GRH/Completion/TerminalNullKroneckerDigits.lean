import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKronecker
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Core.CommonLemmas

/-! Decoding the literal lifted exponent under an entrywise radix bound.
No total-degree hypothesis is necessary and the width may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingKronecker (substitutedExponent labelRange)
open private digitBody from IPRADerivations.Foundations.ConstantRadixPacking
open private degreeBody degree_body_at exponentBody from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem as_packed (A b N : PTm n) :
    substitutedExponent A b N = packed degreeBody N A b := by
  simp only [substitutedExponent,exponentBody,packed,LeanProofs.IPRA.Foundations.ConstantRadixPacking.weightedDigitBody,
    digitBody,degreeBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem entry_exponent_lt (A b N : PTm n) (h : Γ ⊢[PRAAx] labelRange A N b) :
    Γ ⊢[PRAAx] lt (substitutedExponent A b N) (pw b N) := by
  rw [as_packed]
  apply packed_lt
  simpa only [degree_body_at,labelRange] using h

theorem entry_exponent_digit (A b N i : PTm n) (h : Γ ⊢[PRAAx] labelRange A N b)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dg b i (substitutedExponent A b N) ≐ entry A i := by
  rw [as_packed,← degree_body_at]
  refine packed_digit degreeBody N A b i ?_ hi
  simpa only [degree_body_at,labelRange] using h

theorem kronecker_lt (p J b A N : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] labelRange A N b) :
    Γ ⊢[PRAAx] lt (kroneckerExponent p J b A N) (pw p J * pw b N) :=
  lt_congr (kronecker_scale p J b A N).eqSymm (.eqRefl _)
    (Order.mul_lt_mul_left (pw_one_le hp J) (entry_exponent_lt A b N h))

theorem kronecker_division (p J b A N : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] (quo (kroneckerExponent p J b A N) (pw p J) ≐ substitutedExponent A b N) ⋏
      (rem (kroneckerExponent p J b A N) (pw p J) ≐ zero) :=
  div_mod_unique_at (Common.pos_of_one_le (pw_one_le hp J))
    ((kronecker_scale p J b A N).eqTrans (add_zero _).eqSymm) (pw_one_le hp J)

theorem kronecker_digit (p J b A N i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] labelRange A N b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dg b i (quo (kroneckerExponent p J b A N) (pw p J)) ≐ entry A i :=
  (congrAp2 remF (congrAp2 quoF (kronecker_division p J b A N hp).andE₁ (.eqRefl _))
    (.eqRefl _)).eqTrans (entry_exponent_digit A b N i h hi)

theorem kronecker_injective (p J b A B N i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] labelRange A N b) (hb : Γ ⊢[PRAAx] labelRange B N b)
    (eq : Γ ⊢[PRAAx] kroneckerExponent p J b A N ≐ kroneckerExponent p J b B N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry A i ≐ entry B i :=
  (kronecker_digit p J b A N i hp ha hi).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF (congrAp2 quoF eq (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqTrans
      (kronecker_digit p J b B N i hp hb hi))

#print axioms entry_exponent_lt
#print axioms entry_exponent_digit
#print axioms kronecker_lt
#print axioms kronecker_division
#print axioms kronecker_digit
#print axioms kronecker_injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
