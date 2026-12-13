import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullScaleLift

/-! Express row scales as natural numbers acting on all coordinates
of a packed vector. The empty product has the correctly reduced unit. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_entry (q F c X Y l : PTm n) (h : Γ ⊢[PRAAx] scaledCoordinates q F c X Y)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry Y l ≐ rem (c * entry X l) q := by
  ipra_elim h at l with [hl] using [scaledCoordinates,subst_entry]

theorem unit_reduced (P l : PTm n) (pos : Γ ⊢[PRAAx] le one (modulus P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (unit P) l ≐ rem (one * entry (unit P) l) (modulus P) := by
  have e : Γ ⊢[PRAAx] entry (unit P) l ≐ digit (modulus P) (unitWord P) l :=
    residue_word_vector_at _ _ _ _ hl
  ipra_rw [one_mul,e]
  exact (rem_rem' _ (Common.pos_of_one_le pos)).eqSymm

theorem scale_unit (p F S H : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let P := liftPacket p F S H
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F one (unit P) (unit P) := by
  intro P
  have e := lift_fields (Γ := Γ) p F S H
  have hq := lift_positive p F S H hp
  ipra_rw [e.andE₂.eqSymm,e.andE₁.eqSymm] using [subst_scaledCoordinates]
  unfold scaledCoordinates P
  ipra_enter [hl] with [hq] using [subst_unit,subst_entry,modulus,width,subst_liftPacket]
  exact unit_reduced _ _ hq hl

#print axioms scale_entry
#print axioms unit_reduced
#print axioms scale_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
