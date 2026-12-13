import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandSite

/-! Start the prefix at the lifted unit. The initial width can already exceed one if the coupling parameter J is positive. -/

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

theorem basis_prefix (q F W : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] withinBand q F W (coordinateVector F zero) := by
  unfold withinBand
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hw] using [subst_coordinateVector,subst_band]
  ipra_scope l sh Δ shifting [q,F,W]
  have eq := coordinate_vector_at F' zero l hl
  ipra_cases (lt_or_le l W') as [low,high] with [hl,hq,hw,eq]
  · refine .eqTrans ?_ (band_start _ _ _ _ _ low hl).eqSymm
    have tiny := lt_of_le_of_lt (Common.eqb_le_one l zero) (show _ ⊢[PRAAx] lt one q' from hq)
    have h := lt_congr eq.eqSymm (.eqRefl _) tiny
    exact (div_mod_unique_at (Common.pos_of_one_le (le_trans Common.one_le_two hq))
      (show _ ⊢[PRAAx] entry (coordinateVector F' zero) l ≐ q'*zero + entry (coordinateVector F' zero) l by
        ipra_ring) h).andE₂.eqSymm
  · have ne := Common.ne_of_lt (show _ ⊢[PRAAx] lt zero l from le_trans hw high)
    exact eq.eqTrans ((eqb_of_ne (.impI (ne.wk.impE Prf.hyp0.eqSymm))).eqTrans
      (band_end _ _ _ _ _ high hl).eqSymm)

#print axioms basis_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
