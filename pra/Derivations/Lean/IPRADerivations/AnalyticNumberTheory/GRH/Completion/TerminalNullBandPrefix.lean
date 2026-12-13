import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandRead

/-! Record an exact prefix representation for iterating the product. Extending the reserved degree range by zero padding preserves this representation. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withinBand (q F W A : PTm n) := A ≐ band q F W A zero
ipra_subst withinBand

theorem band_start (q F W A i : PTm n) (hi : Γ ⊢[PRAAx] lt i W) (hl : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] entry (band q F W A zero) i ≐ rem (entry A i) q := by
  have e := (zero_add (Γ := Γ) i).eqSymm
  exact (entry_congr (.eqRefl _) e).eqTrans
    (band_at q F W A zero i hi (lt_congr e (.eqRefl _) hl))

theorem band_end (q F W A i : PTm n) (hi : Γ ⊢[PRAAx] le W i) (hl : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] entry (band q F W A zero) i ≐ zero := by
  have high := le_congr (Common.mul_one_right W).eqSymm (.eqRefl _) hi
  have eq := band_above q F W A zero i hl high
  ipra_rw [mul_zero] at eq using [subst_entry,subst_band]
  exact eq

theorem join_prefix (w : PTm 2) (q F W L A x M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le (W*L) M) :
    Γ ⊢[PRAAx] withinBand q F M (joinBands w q F W L A x) := by
  unfold withinBand
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hM] using [subst_band,subst_joinBands]
  ipra_scope l sh Δ shifting [q,F,W,L,A,x,M]
  ipra_cases (lt_or_le l M') as [low,high] with [hl,hq,hM]
  · refine .eqTrans ?_ (band_start _ _ _ _ _ low hl).eqSymm
    have eq := weighted_vector_at (joinWeight w) joinBand q' F' L' (joinData q' F' W' A' x') l hl
    exact eq.eqTrans ((rem_rem' _ (Common.pos_of_one_le hq)).eqSymm.eqTrans
      (congrAp2 remF eq.eqSymm (.eqRefl _)))
  · exact (join_above _ _ _ _ _ _ _ _ hl (le_trans hM high)).eqTrans
      (band_end _ _ _ _ _ high hl).eqSymm

#print axioms band_start
#print axioms band_end
#print axioms join_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
