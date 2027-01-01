import IPRADerivations.Analysis.Polynomials.Horner.RationalConstantDictionary
import IPRADerivations.Foundations.SequenceRowMajorIndicator
import IPRADerivations.Foundations.SequenceTailResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryMask

/-! # A dictionary and class addresses for the ordinary auxiliary columns

The first address in the supplement gives zero. The following blocks
store one integral generator per column. A translated class gets the
block of that column only if its label is the designated one. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr tailResidues tailResidues_lt)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (indicatorRows indicatorRows_length
  indicatorRows_hit indicatorRows_miss prefixAddresses prefixAddress_tail)
open GaussianPolynomialDeterminantTerms (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrincipalSlots (groupSize)
open RationalConstantEvaluation (dictionary dictionary_length dictionary_index dictionary_at dictionary_zero
  constantRow)
open RationalGaussianEmbedding (scalarZero)
open SpreadColumnBasis (width)
open TerminalLatticeSample (polynomial subst_polynomial)
open TerminalLiftBranchCost (pairedTarget slots)
open TerminalTraceGram renaming Data → TraceData

structure ColumnChoices where
  shifts : PTm 1
  addresses : PTm 1
  classes : PTm 1
  generators : PTm 1

namespace ColumnChoices

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request)

def generatorTable :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  SpreadColumnBasis.generators (pairedTarget S cutoffCoordinate t) (slots S cutoffCoordinate t)

def generatorCount :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  width (pairedTarget S cutoffCoordinate t) (slots S cutoffCoordinate t)

def picks (k : PTm 1) := tailResidues u.generators zero k (generatorCount q)

def translations (k : PTm 1) := tailResidues u.shifts zero k (groupSize (var 0))

def constants (k N m : PTm 1) := dictionary (generatorTable q) (u.picks q k) k N m

def addressRows (b r k N H : PTm 1) :=
  indicatorRows u.addresses u.classes r k (liftCount b (var 0)) N H

def install (b r : PTm 1) (d : TraceData 1) (y : PoolSide) : PoolSide :=
  let V := u.addressRows b r d.columns d.coordinates (length y.values)
  let T := prefixAddresses V r (liftCount b (var 0)) d.support d.coordinates
  {y.onLifts b (u.translations d.columns) T d.columns with
    supplement := u.constants q d.columns d.coordinates d.degree}

theorem pick_lt {Γ : List (Fm PTm 1)} {j k : PTm 1} (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt (entry (u.picks q k) j) (generatorCount q) :=
  tailResidues_lt _ _ _ _ _ hj (zero_le _) (Common.one_le_succ _)

theorem translation_lt {j k : PTm 1} (hx : dominatesAt M z (var 0)) (hj : lt j k ∈ theory M z) :
    lt (entry (u.translations k) j) (groupSize (var 0)) ∈ theory M z := by
  ipra_derive [hj,hg := hx.group_size_pos]
  exact tailResidues_lt _ _ _ _ _ hj (zero_le _) hg

theorem direct_address (b r : PTm 1) (d : TraceData 1) (y : PoolSide)
    (h j τ l : PTm 1) (hx : dominatesAt M z (var 0))
    (hh : lt h (rowCount b (var 0)) ∈ theory M z)
    (hj : lt j d.columns ∈ theory M z) (ha : le r j ∈ theory M z)
    (ht : lt τ (groupSize (var 0)) ∈ theory M z) :
    let L := u.translations d.columns
    let i := responseClass b (var 0) b L h j τ
    let V := u.addressRows b r d.columns d.coordinates (length y.values)
    let Y := u.install q b r d y
    (cell (fstT (cell Y.responses h j)) τ l ≐ entry (entry (entry V j) i) l) ∈ theory M z := by
  intro L i V Y
  let T := prefixAddresses V r (liftCount b (var 0)) d.support d.coordinates
  have read := hx.response_address_direct b L T l hh hj (u.translation_lt hx hj) ht
  ipra_derive [read,hj,ha]
  have hv := lt_congr (.eqRefl _) (indicatorRows_length u.addresses u.classes r d.columns
    (liftCount b (var 0)) d.coordinates (length y.values)).eqSymm hj
  have e := prefixAddress_tail V r (liftCount b (var 0)) d.support d.coordinates j ha hv
  exact read.eqTrans (entry_congr (entry_congr e (.eqRefl i)) (.eqRefl l))

theorem installed_zero {Γ : List (Fm PTm 1)} (b r F J : PTm 1) (d : TraceData 1) (y : PoolSide) :
    let Y := u.install q b r d y
    Γ ⊢[PRAAx] polynomial (Y.withScalar q F J d.degree).values (length y.values+zero) ≐
      constantRow scalarZero d.degree := by
  intro Y
  have hk : Γ ⊢[PRAAx] lt zero (length Y.supplement) :=
    le_congr (.eqRefl _) (dictionary_length _ _ _ _ _).eqSymm (Common.one_le_succ _)
  exact (Y.auxiliary_polynomial q F J d.degree zero hk).eqTrans (dictionary_zero _ _ _ _ _)

theorem installed_entry {Γ : List (Fm PTm 1)} (b r F J : PTm 1) (d : TraceData 1) (y : PoolSide)
    {j l : PTm 1} (hj : Γ ⊢[PRAAx] lt j d.columns) (hl : Γ ⊢[PRAAx] lt l d.coordinates) :
    let Y := u.install q b r d y
    Γ ⊢[PRAAx] polynomial (Y.withScalar q F J d.degree).values (length y.values+succ (j*d.coordinates+l)) ≐
      constantRow (cell (generatorTable q) l (entry (u.picks q d.columns) j)) d.degree := by
  intro Y
  have hk := dictionary_index (generatorTable q) (u.picks q d.columns) _ _ d.degree j l hj hl
  exact (Y.auxiliary_polynomial q F J d.degree _ hk).eqTrans (dictionary_at _ _ _ _ _ _ _ hj hl)

#print axioms pick_lt
#print axioms translation_lt
#print axioms direct_address
#print axioms installed_zero
#print axioms installed_entry

end ColumnChoices
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
