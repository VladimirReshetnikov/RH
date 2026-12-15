import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridPrefactor

/-! # Test the exponent against the powered Fourier product before projection

Both sides of the modular comparison use the same extension and
Fourier matrix. Equality is needed only at the requested degree. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.PTm (num)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_expansion (v : FamilyNetwork 1) (b d S s t A W r j : PTm 1) (G : PTm 2)
    (hd : le one d ∈ theory M x) (hr : le one r ∈ theory M x) :
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ theory M x
    let index := fun e => Algebra.FiniteSeries.wordIndex d L e d
    let raw := fun e => wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) r e d
    coefficients p A (Algebra.FiniteSeries.wordBlock d L) ∈ theory M x →
    (∀ e, word e → (entry (threeGridExpansion v b d S s t W) (index e) ≐
      entry (threeGridPowerTable v b d s t A r) (index e)) ∈ theory M x) →
    (∀ e, word e → ((d ≐ num 4*j ⋏ inst2 G e (var 0) ≐ unitWeight (raw e) (pw (num 28) j)) ⋎
      (raw e ≐ scalarZero ⋏ inst2 G e (var 0) ≐ scalarZero)) ∈ theory M x) →
    threeSource v (theory M x) b d G := by
  intro p z L word index raw ha change value
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let y := quarticReturn q p D S s (pred q * primePowerInverse p k two)
  let U := jetMap quarticRetraction (Algebra.FiniteSeries.wordBlock d L) y W
  refine three_source_of_grid v b d S s t A U r j G hd hr ha ?_ value
  intro e w
  have ctx := prepend hd (prepend w (prepend (change e w) (by simp [Uses] : Uses (theory M x) [])))
  have hi := word_index_lt d L e d (item ctx 1) (le_refl _)
  refine close (maximal M x) ctx ?_
  refine (entry_congr (three_grid_prefactor v b d S s t W (item ctx 0)).eqSymm (.eqRefl _)).eqTrans ?_
  exact (jet_map_at quarticRetraction _ _ _ _ hi).eqTrans
    ((congrInst2 quarticRetraction (item ctx 2) (.eqRefl _)).eqTrans
      (jet_map_at quarticRetraction _ _ _ _ hi).eqSymm)

#print axioms three_source_of_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
