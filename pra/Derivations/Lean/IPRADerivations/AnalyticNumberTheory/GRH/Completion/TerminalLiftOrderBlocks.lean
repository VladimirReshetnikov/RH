import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftOrderedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalPlaces
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitLabelPermutation
import IPRADerivations.Foundations.PermutationComposition

/-! # Computing the places used by the lift

The two original residue tables give the inputs to the row formula
before conjugation. The corresponding grid coordinate after
conjugation has label equal to the product of the two unit labels
modulo the conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Foundations.PermutationTables (compose compose_at sitePermutation site_permutation_compose)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ClassOneCount (rawBody class_rank)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ReducedResidues (grouped_sites grouped_label label unitAction label_permutation label_permutation_read)
open TerminalGainArchLiftDiagrams (size)
open TerminalGainCofinalPlaces (place_guards fibre_read lifted_units)
open TerminalGainCofinalSource (data)
open TerminalNullFrame (residueOrders residueWeights)
open TerminalRateDiagramRows (rowProgram rowData)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def placeIndex (i : PTm 1) :=
  entry (diagramOrder s.leftModulus (conductor s.leftModulus x) (fixedPlaces s x t)) i

def placeForward (r : PTm 1) :=
  let q := s.leftModulus
  let Q := conductor q x
  compose (unitAction Q (label Q r)) (diagramOrder q Q (fixedPlaces s x t)) (fullCount q x)

def placeInverse (r : PTm 1) :=
  let q := s.leftModulus
  let Q := conductor q x
  compose (inverseOrder q Q (fixedPlaces s x t)) (unitAction Q (PowerResidue.inv (label Q r) Q))
    (fullCount q x)

theorem place_permutation {r : PTm 1} (hr : Γ ⊢[PRAAx] lt r (fullCount s.leftModulus x)) :
    Γ ⊢[PRAAx] sitePermutation (placeForward s x t r) (placeInverse s x t r) (fullCount s.leftModulus x) :=
  site_permutation_compose (label_permutation hr)
    (grouped_sites rawBody selectedBody (conductor s.leftModulus x) s.leftModulus (fixedPlaces s x t))

theorem conjugate_label {r i : PTm 1}
    (hr : Γ ⊢[PRAAx] lt r (fullCount s.leftModulus x))
    (hi : Γ ⊢[PRAAx] lt i (fullCount s.leftModulus x)) :
    let Q := conductor s.leftModulus x
    let j := entry (placeForward s x t r) i
    Γ ⊢[PRAAx] lt j (fullCount s.leftModulus x) ⋏
      label Q j ≐ rem (label Q r * label Q (placeIndex s x t i)) Q := by
  intro Q j
  have u := grouped_label rawBody selectedBody Q s.leftModulus (fixedPlaces s x t) hi
  have h := label_permutation_read hr u.andE₁
  have e := compose_at (unitAction Q (label Q r)) (diagramOrder s.leftModulus Q (fixedPlaces s x t)) hi
  exact .andI (lt_congr e.eqSymm (.eqRefl _) h.andE₁)
    ((entry_congr (.eqRefl _) e).eqTrans h.andE₂)

theorem ordered_edge_row (i j a : PTm 1)
    (hq : Γ ⊢[PRAAx] le (num 3) s.leftModulus)
    (four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hi : Γ ⊢[PRAAx] lt i (fullCount s.leftModulus x)) :
    let d := data s x t one zero
    let Q := conductor s.leftModulus x
    let u := placeIndex s x t i
    Γ ⊢[PRAAx] inst2 rowProgram a (pairT i (rowData s x t j)) ≐
      size d.rank (auxiliaryRank x) (entry (residueOrders Q s.leftModulus x d.base) u)
        (entry (residueWeights Q d.places x d.far d.base) u) j a := by
  intro d Q u
  have htwo : Γ ⊢[PRAAx] le two s.leftModulus := le_of_lt hq
  have valid := place_guards s x t large (le_trans Common.one_le_two htwo) four
  have first := class_rank s.leftModulus Q (totalPlaceCount x) htwo
    (fibre_read _ _) (lifted_units _ _ htwo six)
  have read := ordered_place s.leftModulus Q d.places (totalPlaceCount x) i hq
    valid.andE₁ valid.andE₂ first hi
  exact ordered_rows Q s.leftModulus d.places x d.far d.base (totalPlaceCount x) (length d.places)
    i u j d.rank (auxiliaryRank x) a read.andE₁ read.andE₂

#print axioms place_permutation
#print axioms conjugate_label
#print axioms ordered_edge_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
