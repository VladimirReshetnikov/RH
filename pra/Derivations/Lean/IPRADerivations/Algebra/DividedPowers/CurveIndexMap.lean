import IPRADerivations.Algebra.DividedPowers.TranslatedMap
import IPRADerivations.Algebra.DividedPowers.TranslatedDilation
import IPRADerivations.Algebra.FiniteSeries.JetMapDilation
import IPRADerivations.Algebra.FiniteSeries.JetMapRescale

/-! # Transfer the translated coordinate's divisibility to the extension

Map its exact dilation witness. The inverse map on coefficients
plays no role in this direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open TableRing
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [ModularCoefficients] [CoordinateCoefficients] [UnitReduction]

theorem jet_map_curve_index (φ : PTm 2) (p k D R S J r s x X d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p D (succ d)
        (jetRescale q D R S (succ d) X (translatedCoordinate p k D R S d a))) :
    let q := pw p k
    Γ ⊢[PRAAx] indexDivisible p J (succ d) (jetRescale q J r s (succ d)
      (inst2 φ X x) (translatedCoordinate p k J r s d (inst2 φ a x))) := by
  intro q
  let Y := jetRescale q D R S (succ d) X (translatedCoordinate p k D R S d a)
  have pos := le_trans Common.one_le_two hq
  have fixed := jet_rescale_fixed q D R S (succ d) X (translatedCoordinate p k D R S d a) hq hD hR
  have norm := (jet_mul_unit_as_scale_one q D R S (succ d) Y hq hD hR).eqSymm.eqTrans fixed
  have lift := jet_dilation_quotient _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) norm div
  have act := (jet_const_mul q D R S (succ d) (coeffUnit q D R S) Y pos).eqSymm.eqTrans
    ((jet_mul_comm _ _ _ _ _ _ _ pos hD).eqTrans fixed)
  have image := jet_map_dilation_eq φ q D R S q J r s x _ _ _ _ pos pos hom act lift
  have eq := image.eqTrans ((jet_map_rescale φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _)
      (jet_map_translated_y φ p k D R S J r s x d a hq hD hR hJ hr hom)))
  ipra_rw [eq.eqSymm] using [subst_indexDivisible]
  exact index_divisible_dilation _ _ _ _ _ hp hk

#print axioms jet_map_curve_index

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
