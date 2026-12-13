import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandExtend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixCoordinates

/-! Append an actual replayed determinant product to the prefix, reading at an arbitrary pivot. The factor row need not be earlier than the pivot row. -/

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


theorem site_step (Z l i j : PTm n)
    (low : Γ ⊢[PRAAx] withinBand (pw p (succ H)) F (siteWeight p J c s) Z)
    (hl : Γ ⊢[PRAAx] lt l (siteWeight p J c s))
    (hi : Γ ⊢[PRAAx] lt i f.size) (hj : Γ ⊢[PRAAx] lt j f.size) :
    let W := replayTable p F S H m J U M K A B E N r s
    let T := transportTerm p F S H W f.diagram f.marking f.fibres f.count f.size i
    let b := siteWeight p J c s
    let b' := siteWeight p J c (succ s)
    Γ ⊢[PRAAx] lt (b*entry f.pivots j+l) b' ⋏ extendsBand p F S H b b' Z T (entry f.pivots j) l := by
  intro W T b b'
  have room := (f.digit_capacity p F J c Q s hp hs fit localFit).andE₁
  have loc := pivot_location _ _ _ _ _ (f.table_identity valid) hj
  have next : Γ ⊢[PRAAx] le (b*f.extent) b' :=
    le_congr (.eqRefl _) (site_weight_succ p J c s).eqSymm (mul_le_mul_left b localFit.andE₁)
  have row := f.site_transport_row p F S H m J c U M K A B E N r Q s hp valid hm hN hs fit localFit same i hi
  have spacedRow := eval_spaced p F S H (siteShift J c s) f.radix f.extent i f.coefficients f.size f.extent
    hp (Common.one_le_succ _) f.extent_bound room
  exact .andI (lt_of_lt_of_le (band_lt b _ _ _ loc hl) next)
    (extend_band rowLiftWeight evalPower _ _ _ _ _ _ _ _ _ _ _ _ hp room next hl loc low row spacedRow)

#print axioms site_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Family
