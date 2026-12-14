import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogue

/-! Certify every entry at once, including the empty product. Natural coordinate multipliers need no separate bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open private split_pair from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDecode

theorem catalogue_entry_valid (p Q b F W A J L R c Y r i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] labelRange A L r)
    (hc : Γ ⊢[PRAAx] integral p c)
    (hi : Γ ⊢[PRAAx] lt i (catalogueSize p Q b F W J L)) :
    Γ ⊢[PRAAx] recordValid p Q r b F (entry (catalogue p Q b F W A J L R c Y) i) := by
  ipra_rw [catalogue_at p Q b F W A J L R c Y i hi] using [subst_recordValid]
  have h := split_pair (pw (Q*b*W) (repeatedCount p J L)) (pw F (repeatedCount p J L)) i hi
  exact enumerated_record p Q b F W A J L _ _ r R _ hp ha h.andE₁ h.andE₂.andE₁
    (integral_multiply _ _ _ hp hc (VectorJet.nat_integral _ _ hp))

theorem catalogue_valid (p Q b F W A J L R c Y r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] labelRange A L r)
    (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] validWords p Q r b F (catalogue p Q b F W A J L R c Y) (catalogueSize p Q b F W J L) := by
  unfold validWords
  ipra_enter [hi] with [hp,ha,hc] using [subst_prime,subst_labelRange,subst_integral,
    subst_catalogueSize,subst_catalogue]
  ipra_scope i sh Δ shifting [p,Q,b,F,W,A,J,L,R,c,Y,r]
  exact catalogue_entry_valid p' Q' b' F' W' A' J' L' R' c' Y' r' i hp ha hc hi

#print axioms catalogue_entry_valid
#print axioms catalogue_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
