import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianTranslationOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAxisOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAxisTranslations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselWindow

/-! # Ordinary Gaussian tests with the identity fixed

For each prime it suffices to control the single-cut mass, unitarity,
and translation of the unprojected errors on one axis. The translation
test at the identity supplies the Gram comparison as well. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (identityRow gram_of_translations)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open OrdinaryInvolutionQueryRule (Request)
open RationalProjectedEnergy.Regular (pointAction_origin)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (axisModel_origin)

variable (r : Request) (w : RegularWitness) (v : SeedPair) (reference : Bool)
  (a W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def identityModels (side : Bool) := axisModels reference (fun j => identityRow (T j)) side

def identityArgs (side : Bool) := axisArgs r w a s (fun j => pairT s (t j)) side

def identityTests :=
  let B := identityModels reference T
  let u := identityArgs r w a s t
  let tests := translationLevel r w W s B u true ⋏ translationLevel r w W s B u false
  if reference then tests else le one (s*two) ⋏ tests

theorem retained_of_identity (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s (identityModels reference T)
      (identityArgs r w a s t) true) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] retainedGramTest r w W s (identityModels reference T)
      (identityArgs r w a s t) := by
  let e := querySpan r w.projection.span
  have fields := bessel_fields r w false hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁.andE₁
  have U := pointAction_origin e.d e.f hq hp
  have V := axisModel_origin (r := rank (nearRank cutoffCoordinate)) (k := sourceRank cutoffCoordinate)
    false reference (T true) e.f s (t true) a fields.andE₁ fields.andE₂.andE₁
  exact gram_of_translations hq hp U V h.andE₂.andE₂

#print axioms retained_of_identity

theorem gram_of_identity (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s (identityModels reference T)
      (identityArgs r w a s t) true) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianGramBounds r w v W s (identityModels reference T)
      (identityArgs r w a s t) :=
  gram_of_retained r w v W s _ _ hN (retained_of_identity r w reference a W s T t hN h)

theorem gaussian_of_identity (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] identityTests r w reference a W s T t) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianTests r w v reference a W s
      (identityModels reference T) (identityArgs r w a s t) := by
  let B := identityModels reference T
  let u := identityArgs r w a s t
  have level (side : Bool)
      (l : [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s B u side) :=
    measurements_of_entries r w v W s B u side hN (errors_of_translations r w v W s B u side hN l)
  have gram := gram_of_identity r w v reference a W s T t hN
  apply gaussian_of_axes r w v reference a W s (fun j => identityRow (T j)) (fun j => pairT s (t j))
  cases reference
  · exact .andI h.andE₁ (.andI (level true h.andE₂.andE₁)
      (.andI (level false h.andE₂.andE₂) (gram h.andE₂.andE₁)))
  exact .andI (level true h.andE₁) (.andI (level false h.andE₂) (gram h.andE₁))

#print axioms gram_of_identity
#print axioms gaussian_of_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
