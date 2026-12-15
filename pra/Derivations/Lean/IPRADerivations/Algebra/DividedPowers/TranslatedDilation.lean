import IPRADerivations.Algebra.DividedPowers.OrdinaryDilationWitness
import IPRADerivations.Algebra.DividedPowers.TranslatedCubic
import IPRADerivations.Algebra.FiniteSeries.UnivariateDivision
import IPRADerivations.Algebra.FiniteSeries.UnitReduction
import IPRADerivations.Algebra.FiniteSeries.JetRescaleInitial
import IPRADerivations.Algebra.FiniteSeries.JetDilationEvaluation
import IPRADerivations.Algebra.FiniteSeries.RescaleEvaluation

/-! # Index divisibility in the ordinary jet ring of the curve

For a principal series the embedded divisibility formula
is equivalent to membership in the image of dilation. The
x-coordinate belongs to that image by the cubic iteration. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients Cleared

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescaled_principal (q F R S X d T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (init : Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q F R S) :
    Principal ⟨q, F, R, S, succ d, hq, hF, hR⟩ (jetRescale q F R S (succ d) X T) :=
  ⟨jet_rescale_fixed _ _ _ _ _ _ _ hq hF hR, jet_rescale_initial _ _ _ _ d X _ hq hF hR init⟩

variable [CoordinateCoefficients] [UnitReduction]

theorem index_divisible_iff_dilation (p k F R S d T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    Principal c T → ((Γ ⊢[PRAAx] indexDivisible p F (succ d) T) ↔
      IsDilation c p (ofJet c T)) := by
  intro q hq c ht
  constructor
  · intro div
    have norm := (jet_mul_unit_as_scale_one q F R S (succ d) T hq hF hR).eqSymm.eqTrans ht.fixed
    exact ⟨indexQuotient p F (succ d) T, of_jet_congr c
      (jet_dilation_quotient _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) norm div)⟩
  · intro h
    obtain ⟨W, eq⟩ := h.witness ht
    ipra_rw [eq.eqSymm] using [subst_indexDivisible]
    exact index_divisible_dilation p k F d W hp hk

variable [ModularCoefficients] [MonicCoefficients]

theorem translated_x_dilation_witness (p k F R S X d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hd : Γ ⊢[PRAAx] le one d)
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a))) :
    let q := pw p k
    let D := jetRescale q F R S (succ d) X
    let x := D (translatedX p k F R S d a)
    let y := D (translatedCoordinate p k F R S d a)
    let y₀ := indexQuotient p F (succ d) y
    let x₀ := evalJet q F R S d (succ d) y₀ (cubicIteration q F R S d a d)
    Γ ⊢[PRAAx] jetDilation q F (succ d) p x₀ ≐ x := by
  intro q D x y y₀ x₀
  have fixed := (jet_mul_unit_as_scale_one q F R S (succ d) y hq hF hR).eqSymm.eqTrans
    (jet_rescale_fixed _ _ _ _ _ _ _ hq hF hR)
  have lift := jet_dilation_quotient _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) fixed div
  refine (jet_dilation_eval _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (eval_jet_congr _ _ _ _ _ _ lift (.eqRefl _)).eqTrans ?_
  exact (jet_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _)
      (translated_x_polynomial p k F R S d a hp hq hF hR hd).eqSymm)

theorem translated_x_dilation (p k F R S X d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a))) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    IsDilation c p (ofJet c (jetRescale q F R S (succ d) X (translatedX p k F R S d a))) := by
  intro q hq c
  exact ⟨_, of_jet_congr c (translated_x_dilation_witness p k F R S X d a hp hq hF hR hd div)⟩

#print axioms translated_x_dilation_witness
#print axioms rescaled_principal
#print axioms index_divisible_iff_dilation
#print axioms translated_x_dilation

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
