import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSamplePrice

/-! In a column paying one prime factor per slot, the valuation of
the shared fraction depends only on the exponential order. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply value_of_representation subst_value)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
open Valuation (val)
open ValuationMul (val_one val_congr)
local notation "ν" => RationalPrimeValuation.value
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open RationalIntegerNormalization (normalize subst_normalize)
open TerminalJetExponential (scalar scalar_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderCost (p D I i : PTm n) := ZT.ofNat i + ν p (scalar p D I i)

theorem charged_value (p V D I J G Z C i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] chargedSpots p V D I G Z C i) :
    Γ ⊢[PRAAx] ZT.eq (ν p (blendFactor p V D (sharedPack p V D I J i G Z C)))
      (orderCost p D I i) := by
  let c := totalDegree C i
  let y := pw p c * gradeInput Z i
  have q := charged_prefix _ _ _ _ _ _ _ _ hp h
  have eq := (pack_factor p V D J i (endList p J zero G i) (endList p J one Z i)
    (seriesExtra V D I G i c)).eqTrans (series_power_fraction _ _ _ _ _ _ _ _ _ hp hV hD q.andE₁)
  have a := natural_multiple_value p y (scalar p D I i) hp q.andE₂.andE₁ (scalar_value p D I i hp).andE₁
  unfold sharedPack
  ipra_rw [eq] using [subst_value]
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (val p y)) (ZT.ofNat i) := congrAdd q.andE₂.andE₂ (.eqRefl _)
  unfold orderCost
  change Γ ⊢[PRAAx] ZT.eq (ν p (multiply (GaussianRationalSyntheticBounds.natCode y)
    (scalar p D I i))) _
  apply ZT.derive
  rw [ZT.toZ_eq a.andE₂,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq e]

#print axioms charged_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
