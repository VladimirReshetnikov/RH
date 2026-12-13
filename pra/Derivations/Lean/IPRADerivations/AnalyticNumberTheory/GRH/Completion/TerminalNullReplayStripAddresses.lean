import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripPair

/-! Any nonzero paired coordinate on the two restricted source blocks fixes both slot addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume address subst_address
  slotSite slotHeight slotOrdinal slotRow slot_indices subst_slotSite subst_slotHeight subst_slotOrdinal subst_slotRow)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open Primes (prime)
open Fermat (subst_prime)
open LiftDual (flipMatrix subst_flipMatrix)
open GaussianRationalRowIndependence (transpose_lookup)
open GradeBudget (index partner)
open SiteRead (unitInput)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open GradeBudget (labels tariffs opposite expense item fits both_ends)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sliced_addresses (p F S H Y C Q b m e s t r i j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hs : Γ ⊢[PRAAx] lt s Q) (ht : Γ ⊢[PRAAx] lt t Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hj : Γ ⊢[PRAAx] lt j (slotCount Q b))
    (hl : Γ ⊢[PRAAx] lt l F) :
    let X := sliced p F S H Y C Q b m
    (Γ ⊢[PRAAx] neg (entry (liftPairing p F S H e (X s r) (X t r) i j m) l ≐ zero)) →
    (Γ ⊢[PRAAx] matchesAt b s r i ⋏ matchesAt b t r j) := by
  intro X h
  have left := sliced_scale p F S H Y C Q b m s r i hp hF hs hr hi
  have right := sliced_scale p F S H Y C Q b m t r j hp hF ht hr hj
  have pair := scale_pairing p F S H e _ _ _ _ _ _ _ _ _ _ m hp hF left right
  have eq := ReplaySource.scale_entry _ _ _ _ _ l pair hl
  have live := scalar_live _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) e) eq h
  exact .andI (selector_live _ _ _ _ _ live.andE₁) (selector_live _ _ _ _ _ live.andE₂)

variable (a : FamilyNetwork n)

theorem pair_addresses (H W b e s r i j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hi : Γ ⊢[PRAAx] lt i (slotCount a.Q b)) (hj : Γ ⊢[PRAAx] lt j (slotCount a.Q b))
    (hl : Γ ⊢[PRAAx] lt l a.degree)
    (h : Γ ⊢[PRAAx] neg (pairCell a H W b e s r i j l ≐ zero)) :
    Γ ⊢[PRAAx] matchesAt b s r i ⋏ matchesAt b (partner a e s) r j :=
  sliced_addresses a.p a.degree a.S H (ReplaySource.replayTables a H) (ReplaySource.powers a.p W a.Q b)
    a.Q b a.m (entry a.edges e) s (partner a e s) r i j l hp (a.positive hp) hs
    (both_ends a s e perm hs he).andE₁ hr hi hj hl h

#print axioms sliced_addresses
#print axioms pair_addresses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
