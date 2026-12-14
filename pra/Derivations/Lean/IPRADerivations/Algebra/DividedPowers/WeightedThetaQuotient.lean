import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.DividedPowers.WeightedEvaluation

/-! # Transfer the corrected theta quotient to ordinary jets

Weighting commutes with rescaling, powers and polynomial evaluation.
The correction Z is a separate factor and needs no normalization. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open TableRing

variable [Coefficients] {l : ℕ} {Γ : List (Fm PTm l)} (c : TableContext Γ) (w : PTm 2) (t₀ : PTm l)

theorem weight_map_power (t n : PTm l)
    (hw : Γ ⊢[PRAAx] inst2 w zero t₀ ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w c.q c.F c.R c.S c.N t₀) :
    weightMap c w t₀ (ofTable c (tablePower c.q c.F c.R c.S c.N t n)) =
      ofJet c (jetPower c.q c.F c.R c.S c.N (jetWeights w c.q c.F c.N t₀ t) n) :=
  of_jet_congr c (weights_table_power w _ _ _ _ _ _ _ _ c.hq c.hF c.hR hw hm)

variable [ModularCoefficients]

theorem weighted_theta_quotient (x t Z z P n m : PTm l)
    (hw : Γ ⊢[PRAAx] inst2 w zero t₀ ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w c.q c.F c.R c.S (succ c.N) t₀)
    (h : let M := succ c.N
         let D := jetRescale c.q c.F c.R c.S M
         let j := ofTable (atLength c M)
         j (D z t) = j (tablePower c.q c.F c.R c.S M t n) * j Z *
           j (evalTable c.q c.F c.R c.S m M x P)) :
    let M := succ c.N
    let D := jetRescale c.q c.F c.R c.S M
    let W := jetWeights w c.q c.F M t₀
    let J := ofJet (atLength c M)
    J (D z (W t)) = J (jetPower c.q c.F c.R c.S M (W t) n) * J (W Z) *
      J (evalJet c.q c.F c.R c.S m M (W x) P) := by
  intro M D W J
  let d := atLength c M
  let φ := weightHom d w t₀ hw (weights_mul hm)
  have left : φ (ofTable d (D z t)) = J (D z (W t)) := weight_map_rescale d w t₀ z t
  have power : φ (ofTable d (tablePower c.q c.F c.R c.S M t n)) =
      J (jetPower c.q c.F c.R c.S M (W t) n) := weight_map_power d w t₀ t n hw hm
  have poly : φ (ofTable d (evalTable c.q c.F c.R c.S m M x P)) =
      J (evalJet c.q c.F c.R c.S m M (W x) P) := weight_map_eval d w t₀ m x P hw hm
  have eq := congrArg φ h
  rw [map_mul, map_mul, left, power, poly] at eq
  exact eq

#print axioms weight_map_power
#print axioms weighted_theta_quotient

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
