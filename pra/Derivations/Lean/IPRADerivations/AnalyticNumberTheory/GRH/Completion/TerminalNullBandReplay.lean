import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandRule

/-! A site can discharge the prefix rule from its own family alone. The local proofs can use different families at different sites. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Family

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (f : Family n) (p F S H m J c U M K A B E N r Q s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (valid : Γ ⊢[PRAAx] f.valid)
    (hm : Γ ⊢[PRAAx] le f.rank m) (hN : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon f.shape) N)
    (hs : Γ ⊢[PRAAx] lt s Q) (fit : Γ ⊢[PRAAx] le (pw p J * pw (pw p c) Q) F)
    (localFit : Γ ⊢[PRAAx] f.fitsDigit p c) (same : Γ ⊢[PRAAx] f.siteRectangle p F J c U s)

include hp valid hm hN hs fit localFit same


theorem replay_advance (P T i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i f.size) (hj : Γ ⊢[PRAAx] lt j f.size)
    (pivot : Γ ⊢[PRAAx] entry P s ≐ entry f.pivots j)
    (row : let V := replayTable p F S H m J U M K A B E N r s
      Γ ⊢[PRAAx] entry T s ≐ transportTerm p F S H V f.diagram f.marking f.fibres f.count f.size i) :
    Γ ⊢[PRAAx] bandAdvance p F S H J c P T s := by
  dsimp only [bandAdvance]
  ipra_rw [pivot,row] using [subst_extendsBand]
  refine .impI ?_
  exact f.site_step p F S H m J c U M K A B E N r Q s hp.wk valid.wk hm.wk hN.wk hs.wk fit.wk
    localFit.wk same.wk _ _ i j Prf.hyp0.andE₂ Prf.hyp0.andE₁ hi.wk hj.wk

#print axioms replay_advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Family
