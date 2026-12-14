import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingChoices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelection

/-! Derive validity of the local word test from the bounds on the two selected indices at each occurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem atom_valid (Q r b F W e u l : PTm n)
    (he : Γ ⊢[PRAAx] lt e r) (hu : Γ ⊢[PRAAx] lt u (Q*b*W)) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] factorValid Q r b F (readAtom b W e u l) := by
  have h := address_split Q b W u hu
  have z := factor_atom_at (Γ := Γ) e (indexSite b W u) (indexRow b W u) l (indexLabel W u)
  exact .andI (lt_congr z.andE₁.eqSymm (.eqRefl _) he)
    (.andI (lt_congr z.andE₂.andE₁.eqSymm (.eqRefl _) h.andE₁)
      (.andI (lt_congr z.andE₂.andE₂.andE₁.eqSymm (.eqRefl _) h.andE₂.andE₁)
        (lt_congr z.andE₂.andE₂.andE₂.andE₁.eqSymm (.eqRefl _) hl)))

theorem choices_valid_at (p Q r b F W A J U R L i v : PTm n)
    (ha : Γ ⊢[PRAAx] labelRange A L r)
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i)))
    (hu : Γ ⊢[PRAAx] lt (occurrence U i v) (Q*b*W))
    (hl : Γ ⊢[PRAAx] lt (occurrence R i v) F) :
    Γ ⊢[PRAAx] factorValid Q r b F (occurrence (termChoices p b W A J U R L) i v) := by
  ipra_rw [choices_at p b W A J U R L i v hi hv] using [subst_factorValid]
  exact atom_valid _ _ _ _ _ _ _ _ (selected_edge_lt _ _ _ _ ha hi) hu hl

#print axioms atom_valid
#print axioms choices_valid_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
