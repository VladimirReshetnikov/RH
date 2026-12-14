import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum

/-! Transfer a rational identity with a natural multiplicity to products of scalar residues. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bin_residue (p k a b c N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p a) (hb : Γ ⊢[PRAAx] integral p b)
    (hc : Γ ⊢[PRAAx] integral p c)
    (e : Γ ⊢[PRAAx] multiply a (natCode N) ≐ multiply b c) :
    Γ ⊢[PRAAx] rem (scalarResidue p k a * N) (pw p k) ≐
      rem (scalarResidue p k b * scalarResidue p k c) (pw p k) := by
  have left := VectorJet.multiply_natural N hp (scalar_residue p k a hp ha)
  have right := agree_chain hp (agree_integral_factor hp hb (scalar_residue p k c hp hc))
    (VectorJet.multiply_natural _ hp (scalar_residue p k b hp hb))
  exact SourceEvaluation.residues hp (q_agree_embed hp (agree_chain hp
    (VectorJet.reverse_agreement hp (agree_congr e (.eqRefl _) left)) right))

#print axioms bin_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
