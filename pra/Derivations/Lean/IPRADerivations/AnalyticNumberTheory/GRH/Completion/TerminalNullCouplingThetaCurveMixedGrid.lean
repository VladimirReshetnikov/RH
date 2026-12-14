import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveMixedStep

/-! # Two nested inductions on the mixed speeds

Start with the four corner values, propagate the first two
horizontal rows, and use these to start every vertical column.
Each induction stores only a pair of neighboring tests. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

theorem curve_mixed_row (p k F R S X d a h α δ l m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (first : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ zero m)
    (second : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ one m) :
    Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l m ⋏
      curveMixedTest p k F R S X d a h α δ (succ l) m := by
  ipra_induct l using [subst_curveMixedTest]
  · exact .andI first second
  · ipra_step [ih] with [hp,hd,hk,hF,hR,div] using [subst_prime,subst_curveMixedTest,
      subst_indexDivisible,subst_jetRescale,subst_translatedCoordinate,pw]
    exact .andI ih.andE₂ (curve_mixed_horizontal_step _ _ _ _ _ _ _ _ _ _ _ _ _
      hp hd hk hF hR div ih.andE₁ ih.andE₂)

theorem curve_mixed_column (p k F R S X d a h α δ l m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (hα : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (base : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ zero one)
    (first : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l zero)
    (second : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l one) :
    Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l m ⋏
      curveMixedTest p k F R S X d a h α δ l (succ m) := by
  ipra_induct m using [subst_curveMixedTest]
  · exact .andI first second
  · ipra_step [ih] with [hp,hd,hk,hF,hR,div,hα,base] using [subst_prime,subst_curveMixedTest,
      subst_indexDivisible,subst_jetRescale,subst_translatedCoordinate,subst_coeffUnit,subst_coeffMul,pw]
    exact .andI ih.andE₂ (curve_mixed_vertical_step _ _ _ _ _ _ _ _ _ _ _ _ _
      hp hd hk hF hR div hα base ih.andE₁ ih.andE₂)

theorem curve_mixed_grid (p k F R S X d a h α δ l m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (hα : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (base : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ zero one) :
    Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h α δ l m := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  have hn := Common.one_le_succ (Γ := Γ) d
  have test (i j) := curve_mixed_iff p k F R S X d a h α δ i j hp hd hk hF hR
  refine (curve_mixed_column p k F R S X d a h α δ l m hp hd hk hF hR div hα base ?_ ?_).andE₁
  · refine (curve_mixed_row p k F R S X d a h α δ l zero hp hd hk hF hR div ?_ ?_).andE₁
    · apply (test zero zero).mpr
      rw [mixed_ratio_zero_zero α δ ht hn]
      exact IsDilation.one _ _
    · apply (test one zero).mpr
      rw [mixed_ratio_one_zero α δ ht hn]
      exact IsDilation.one _ _
  · refine (curve_mixed_row p k F R S X d a h α δ l one hp hd hk hF hR div base ?_).andE₁
    apply (test one one).mpr
    rw [mixed_ratio_one_one α δ ht hn]
    exact IsDilation.one _ _

#print axioms curve_mixed_row
#print axioms curve_mixed_column
#print axioms curve_mixed_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
