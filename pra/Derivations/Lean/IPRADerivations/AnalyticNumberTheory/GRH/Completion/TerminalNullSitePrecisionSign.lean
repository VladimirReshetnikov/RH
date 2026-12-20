import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadWord

/-! A lifted determinant uses a modulus-dependent sign. Its residue depends only on the common precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open HeckeColengthResidueDeterminant (signBody signTerm)
open private sign_precision from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDeterminant

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower_sign (p k F S H A m u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) :
    Γ ⊢[PRAAx] rem (inst2 signBody u (data p F S H A m)) (pw p k) ≐ rem (signTerm (pw p k) m u) (pw p k) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  exact (congrAp2 remF (word_sign_at p F S H A m u) (.eqRefl _)).eqTrans
    (sign_precision _ _ _ _ _ (pw_one_le pos _) (pw_one_le pos _)
      (ModularArithmetic.power_factor_of_le p hkH))

#print axioms lower_sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
