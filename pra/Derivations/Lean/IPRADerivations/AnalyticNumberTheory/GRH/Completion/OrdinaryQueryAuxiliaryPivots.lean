import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisSecondary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassIndicator

/-! # Realizing the supplementary pivots of a spanning family

Order the candidates in blocks of generators, one block per lift label.
Use a common group index for the supplementary columns and preserve
the original translations in the selected prefix. The pivot number
determines both the projected class coefficient and the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (tailResidues tailResidues_pad tailResidues_prefix
  tailResidues_at tailResidues_agree)
open LeanProofs.IPRA.Foundations.IntervalBranch (of_le)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarColumnSelection (cell_congr)
open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_congr)
open RationalProjectedEnergy.Regular (classIndicator)
open RationalSignedInteger (natCode)
open SpreadColumnBasis (secondary secondaryClasses secondaryGenerators
  secondary_pick_at secondaryClasses_at secondaryGenerators_at)

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request) (b A B k m r : PTm 1)

def pivots : ColumnChoices :=
  let c := liftCount b (var 0)
  let s := generatorCount q
  {u with
    shifts := tailResidues u.shifts r k one
    classes := secondaryClasses A B k m s c
    generators := secondaryGenerators A B k m s c}

theorem pivot_prefix {Γ : List (Fm PTm 1)} {j K : PTm 1} (hj : Γ ⊢[PRAAx] lt j k)
    (hK : Γ ⊢[PRAAx] lt j K) (hr : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry ((u.pivots q b A B k m r).translations K) j ≐ entry (u.translations K) j := by
  let G := groupSize (var 0)
  have e (V : PTm 1) := (tailResidues_at V zero K G j hK).eqTrans (of_le _ _ (zero_le j))
  exact (e _).eqTrans ((congrAp2 remF (tailResidues_prefix _ r k one j hj hr) (.eqRefl G)).eqTrans
    (e u.shifts).eqSymm)

def projectionEntry (b h a : PTm 1) :=
  let x : PTm 1 := var 0
  embed (multiply (natCode (groupSize x))
    (cell (projectedLift classIndicator b x h b (liftCount b x) zero) zero a))

theorem pivot_factors {h j K : PTm 1} (hx : dominatesAt M z (var 0))
    (hh : lt h (rowCount b (var 0)) ∈ theory M z) (hj : lt j k ∈ theory M z)
    (hK : lt j K ∈ theory M z) (ha : le r j ∈ theory M z) :
    let c := liftCount b (var 0)
    let s := generatorCount q
    let y := u.pivots q b A B k m r
    let t := secondary A B k m (s*c) j
    lt t (s*c) ∈ theory M z →
    (y.classSum b K h j ≐ projectionEntry b h (quo t s)) ∈ theory M z ∧
    (entry (y.picks q K) j ≐ rem t s) ∈ theory M z := by
  intro c s y t ht
  have label : lt (entry y.classes j) c ∈ theory M z := by
    ipra_derive [ht,hj]
    exact lt_congr (secondaryClasses_at A B k m s c j hj).eqSymm (.eqRefl _)
      (Division.quo_lt_of_lt_mul (Common.pos_of_one_le (Common.one_le_succ _)) ht)
  constructor
  · have e := classMask_projected (y.translations K) hx hh (y.translation_lt hx hK) label
    ipra_derive [e,hj,hK,ha]
    have shift := (tailResidues_agree y.shifts zero (groupSize (var 0)) hj hK).eqTrans
      (tailResidues_pad u.shifts r k (groupSize (var 0)) j hj ha)
    have a := secondaryClasses_at A B k m s c j hj
    exact e.eqTrans (embed_congr (multiply_congr (.eqRefl _) (cell_congr (.eqRefl _) shift a)))
  · ipra_derive [hj,hK]
    refine (tailResidues_agree y.generators zero s hj hK).eqTrans ?_
    exact (secondary_pick_at A B k m s c j (Common.one_le_succ _) hj).eqTrans
      (secondaryGenerators_at A B k m s c j hj)

#print axioms pivot_prefix
#print axioms pivot_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
