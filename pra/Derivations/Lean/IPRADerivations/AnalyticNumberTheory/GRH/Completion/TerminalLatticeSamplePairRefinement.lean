import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairEndomorphism
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairIsolation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairSchedule

/-! Refine a coarse conjugation test using the monic relation.
The precision of the test is fixed by F alone. The requested
output precision only changes the mesh charged for the two
monic residuals. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalConjugation (point point_congr point_bound)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open TerminalEulerQuotient (original)
open TerminalGeneratorReadback (value)
open TerminalLatticeSource (radius anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorSize (F C m : PTm n) :=
  let A := multiplier F C m
  GaussianRationalVariableHornerBudget.size A (radius F m) (length A)

def precisionForRoot (F C m D : PTm n) :=
  succ (factorSize F C m)*testDepth F m (one+radius F m) D

ipra_subst factorSize [subst_multiplier]
ipra_subst precisionForRoot [subst_factorSize,subst_testDepth]

theorem original_point (F m x : PTm n) : Γ ⊢[PRAAx]
    point (evaluate (original F m) x) ≐ evaluate (original F m) (point x) :=
  (point_congr (evaluate_congr (monic_coeffs F m).eqSymm (.eqRefl x))).eqTrans
    ((point_value _ _ _).eqTrans (evaluate_congr (monic_coeffs F m) (.eqRefl _)))

theorem transformed (F C m z T : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] preserves F C m)
    (ht : Γ ⊢[PRAAx] le one T) (hz : Γ ⊢[PRAAx] bounded z (radius F m) one)
    (r : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one (succ (factorSize F C m)*T)) :
    Γ ⊢[PRAAx] bounded (evaluate (original F m) (point (value C m z))) one T := by
  have hp := Common.one_le_mul _ _ (Common.one_le_succ (factorSize F C m)) ht
  have b := bounded_product_one_right hp r (TerminalCrossRemainder.horner (multiplier F C m) _ z hz)
  have c := bound_congr (factorization _ _ _ _ hm h).eqSymm (one_mul _) (.eqRefl _) b
  have small := bounded_radius_mono _ (factorSize F C m) _ one T hp ht (by ipra_le sl (zero_le T)) c
  exact bound_congr (original_point _ _ _) (.eqRefl _) (.eqRefl _) (point_bound _ _ _ ht small)

theorem refine_test (F C m u i D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (h : Γ ⊢[PRAAx] preserves F C m) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (precisionForRoot F C m D) u)
    (near : Γ ⊢[PRAAx] conjugates F C m u i (anchor F m)) :
    Γ ⊢[PRAAx] conjugates F C m u i D := by
  let H := one+radius F m
  let T := testDepth F m H D
  have hm := le_trans (Common.one_le_succ _) hi
  have ht : Γ ⊢[PRAAx] le one T := Common.one_le_succ _
  have hp := Common.one_le_mul _ _ (Common.one_le_succ (factorSize F C m)) ht
  have ht' : Γ ⊢[PRAAx] le T (precisionForRoot F C m D) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ _))
  have a := root_bounds F m u i T hi rank ht (le_trans ht' hu)
  have b := root_bounds F m u i _ hi rank hp hu
  have hh : Γ ⊢[PRAAx] le one H := le_add_right _ _
  have hr : Γ ⊢[PRAAx] le one (anchor F m) := Common.one_le_succ _
  have x := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) hr near) a.andE₁
  exact isolate _ _ _ _ _ _ hm rank hh hd x (bounded_radius_mono_one (le_add_left _ one) a.andE₁)
    (transformed _ _ _ _ _ hm h ht b.andE₁ b.andE₂) a.andE₂ near

#print axioms original_point
#print axioms transformed
#print axioms refine_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
