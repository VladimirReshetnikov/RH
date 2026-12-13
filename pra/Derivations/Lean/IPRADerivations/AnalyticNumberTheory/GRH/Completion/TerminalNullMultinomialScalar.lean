import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftRead
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSums

/-! Multiplication by a multinomial coefficient at the full lifted
precision. A mixed term dies modulo p in every basis coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftWeighted (p D H A N X : PTm n) :=
  scalarVector (pw p (succ H)) D (multinomial A N) X
ipra_subst liftWeighted [pw]

theorem scalar_residue (p D H a X l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry (scalarVector (pw p (succ H)) D a X) l) p ≐
      rem (a * entry X l) p := by
  have h := le_trans Common.one_le_two hp.andE₁
  exact (congrAp2 remF (scalar_vector_at _ _ _ _ _ hl) (.eqRefl p)).eqTrans
    (rem_of_multiple_precision _ _ _ _ (pw_one_le h _) h ((pw_succ p H).eqTrans (mul_comm _ _)))

theorem multiple_at_entry (p D X l : PTm n) (h : Γ ⊢[PRAAx] multiple p D X)
    (hl : Γ ⊢[PRAAx] lt l D) : Γ ⊢[PRAAx] dvd p (entry X l) := by
  ipra_elim h at l with [hl] using [multiple,subst_entry,dvd]

theorem scalar_multiple (p D H a X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] dvd p a ⋎ multiple p D X) :
    Γ ⊢[PRAAx] multiple p D (scalarVector (pw p (succ H)) D a X) := by
  unfold multiple
  ipra_enter [hl] with [hp,h] using [Fermat.subst_prime,subst_multiple,subst_scalarVector,pw,dvd]
  ipra_scope l sh Δ shifting [p,D,H,a,X]
  refine (scalar_residue p' D' H' a' X' l hp hl).eqTrans ?_
  ipra_cases h as [d,v] with [hp,hl]
  · exact LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_mul' (ValuationMul.p_pos hp.andE₁) _ d
  · have dv := multiple_at_entry _ _ _ _ v hl
    exact dvd_congr (mul_comm _ _) (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_mul'
      (ValuationMul.p_pos hp.andE₁) _ dv)

theorem lift_weighted_split (p D H e A N X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e) :
    Γ ⊢[PRAAx] multiple p D (liftWeighted p D H A N X) ⋎
      (pureAt A N (pw p e) (lastPositive A N) ⋏ multinomial A N ≐ one) := by
  ipra_cases (multinomial_dichotomy _ _ _ _ hp degree) as [div,pure] with [hp]
  · exact .orI₁ (scalar_multiple _ _ _ _ _ hp (.orI₁ div))
  · exact .orI₂ pure

#print axioms scalar_residue
#print axioms scalar_multiple
#print axioms lift_weighted_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
