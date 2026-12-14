import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveJetDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSeriesAddition
import IPRADerivations.Algebra.DividedPowers.MixedRatioStep
import IPRADerivations.Algebra.DividedPowers.MixedRatioInitial

/-! # The two induction steps for mixed speeds on the curve

The induction predicate compares one finite table with the dilation
of its computed quotient, keeping the test quantifier-free.
Use the ordinary jet ring to prove the successor step and recover
the embedded formula at the end of each step. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def curveMixedTest (p k F R S X d a h α δ l m : PTm n) :=
  let q := pw p k
  let U := mixedRatio q F R S (succ d) (curveSeries p k F R S X d a h) α δ l m
  jetDilation q F (succ d) p (indexQuotient p F (succ d) U) ≐ U
ipra_subst curveMixedTest [subst_jetDilation,subst_indexQuotient,subst_mixedRatio,subst_curveSeries,pw]

theorem curve_mixed_iff (p k F R S X d a h α δ l m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    let T := curveSeries p k F R S X d a h
    (Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l m) ↔
      IsDilation c p (ofJet c (mixedRatio q F R S (succ d) T α δ l m)) := by
  intro q hq c T
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  let U := mixedRatio q F R S (succ d) T α δ l m
  have hu := ht.mixed_ratio α δ l m (Common.one_le_succ d)
  constructor
  · exact fun eq => ⟨indexQuotient p F (succ d) U, of_jet_congr c eq⟩
  · intro hit
    have div := (index_divisible_iff_dilation p k F R S d U hp hd hk hF hR hu).mpr hit
    have norm := (monic_jet_mul_unit_as_scale_one q F R S (succ d) U hq hF hR).eqSymm.eqTrans hu.fixed
    exact jet_dilation_quotient _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) norm div

theorem curve_mixed_horizontal_step (p k F R S X d a h α δ l m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (left : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l m)
    (mid : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ (succ l) m) :
    Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ (succ (succ l)) m := by
  let q := pw p k
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  have dx := translated_x_dilation p k F R S X d a hp hd hk hF hR div
  have pair := curve_series_addition p k F R S X d a h (mixedSpeed q F R S (succ l) m α)
    (coeffUnit q F R S) hp hq hF hR
  have test (i j) := curve_mixed_iff p k F R S X d a h α δ i j hp hd hk hF hR
  refine (test (succ (succ l)) m).mpr
    (mixed_dilation_horizontal α δ l m ht (Common.one_le_succ d) dx pair ?_
      ((test l m).mp left) ((test (succ l) m).mp mid))
  rw [mixed_ratio_one_zero α δ ht (Common.one_le_succ d)]
  exact IsDilation.one _ _

theorem curve_mixed_vertical_step (p k F R S X d a h α δ l m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (hα : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (base : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ zero one)
    (left : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l m)
    (mid : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l (succ m)) :
    Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l (succ (succ m)) := by
  let q := pw p k
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  have dx := translated_x_dilation p k F R S X d a hp hd hk hF hR div
  have pair := curve_series_addition p k F R S X d a h (mixedSpeed q F R S l (succ m) α)
    α hp hq hF hR
  have test (i j) := curve_mixed_iff p k F R S X d a h α δ i j hp hd hk hF hR
  refine (test l (succ (succ m))).mpr
    (mixed_dilation_vertical α δ l m ht (Common.one_le_succ d) hα dx pair ((test zero one).mp base)
      ((test l m).mp left) ((test l (succ m)).mp mid))

#print axioms curve_mixed_iff
#print axioms curve_mixed_horizontal_step
#print axioms curve_mixed_vertical_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
