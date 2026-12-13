import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadWord

/-! A lifted determinant uses a modulus-dependent sign. Its residue depends only on the common precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueDeterminant (signBody sign_body_at signTerm subst_signTerm)
open private sign_precision from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDeterminant

theorem lower_sign (p k F S H A m u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) :
    Γ ⊢[PRAAx] rem (inst2 signBody u (data p F S H A m)) (pw p k) ≐ rem (signTerm (pw p k) m u) (pw p k) := by
  let P := liftPacket p F S H
  let T := productTable P (liftTensor p F H)
  have e : Γ ⊢[PRAAx] inst2 signBody u (data p F S H A m) ≐ signTerm (pw p (succ H)) m u := by
    refine (sign_body_at (modulus P) T (width P) (unit P) A m u).eqTrans ?_
    ipra_rw [(lift_fields (Γ := Γ) p F S H).andE₁] using [subst_signTerm]
  have pos := le_trans Common.one_le_two hp.andE₁
  have factor := (congrAp2 powF (eq_add_of_le hkH) (.eqRefl p)).eqTrans (pw_add p k (monus (succ H) k))
  exact (congrAp2 remF e (.eqRefl _)).eqTrans
    (sign_precision _ _ _ _ _ (pw_one_le pos _) (pw_one_le pos _) factor)

#print axioms lower_sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
