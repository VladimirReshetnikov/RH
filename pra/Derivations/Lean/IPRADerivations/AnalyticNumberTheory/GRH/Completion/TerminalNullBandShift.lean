import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseDistribute

/-! Copy the first W entries of a prefix to the block starting at b. The output is a weighted sum of coordinate vectors in the ambient algebra. -/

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

def bandData (F A b : PTm n) := pairT F (pairT A b)
ipra_subst bandData

def bandWeight : PTm 2 := entry (fstT (sndT (var 1))) (var 0)
def bandBasis : PTm 2 := coordinateVector (fstT (var 1)) (sndT (sndT (var 1)) + var 0)

def band (q F W A b : PTm n) := weightedVector bandWeight bandBasis q F W (bandData F A b)
ipra_subst band

theorem band_weight (F A b i : PTm n) : Γ ⊢[PRAAx] inst2 bandWeight i (bandData F A b) ≐ entry A i := by
  ipra_eval [bandWeight,bandData,subst_entry]

theorem band_basis (F A b i : PTm n) :
    Γ ⊢[PRAAx] inst2 bandBasis i (bandData F A b) ≐ coordinateVector F (b+i) := by
  ipra_eval [bandBasis,bandData,subst_coordinateVector]

theorem band_basis_at (F A b i l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (inst2 bandBasis i (bandData F A b)) l ≐ eqb l (b+i) :=
  (entry_congr (band_basis _ _ _ _) (.eqRefl _)).eqTrans (coordinate_vector_at _ _ _ hl)

theorem band_at (q F W A b i : PTm n) (hi : Γ ⊢[PRAAx] lt i W) (hl : Γ ⊢[PRAAx] lt (b+i) F) :
    Γ ⊢[PRAAx] entry (band q F W A b) (b+i) ≐ rem (entry A i) q := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  refine (weighted_coordinate_single _ _ _ _ _ _ i hi ?_).eqTrans ?_
  · ipra_enter [_hj,ne] with [hl] using [subst_bandData]
    ipra_scope j sh Δ shifting [F,A,b,i]
    refine (band_basis_at _ _ _ _ _ hl).eqTrans (eqb_of_ne (.impI (ne.wk.impE ?_)))
    exact (add_monus' j b').eqSymm.eqTrans
      ((congrMonus Prf.hyp0.eqSymm (.eqRefl b')).eqTrans (add_monus' i' b'))
  · have tip := (band_basis_at F A b i _ hl).eqTrans (eqb_of_eq (.eqRefl _))
    exact congrAp2 remF ((congrMul (band_weight _ _ _ _) tip).eqTrans (Common.mul_one_right _)) (.eqRefl _)

#print axioms band_weight
#print axioms band_basis
#print axioms band_basis_at
#print axioms band_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
