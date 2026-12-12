import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMonic
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness

/-! Find a solver sample near each original generator image.
Evaluate the reconstructed product at that image, charging both
the coefficient error and the residual of the recovered relation.
A primitive recursive search selects a factor at most 1/R away. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianExactMonicSampleBounds (samples samples_coefficient_error)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReconstruction (reconstruct reconstruct_length product product_evaluation)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalProductWitness (selected selected_range selected_distance)
open TerminalGeneratorHankel (images)
open TerminalGeneratorMonic (input residual)
open TerminalGeneratorRelation (cost)
open TerminalGeneratorSide (generator)
open TerminalTraceGenerator (relation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def polynomial (A m : PTm n) := input (relation A m) m
def roots (A m S : PTm n) := samples (polynomial A m) m S
def budget (m H Q : PTm n) := succ m*pw H m*one + cost m H Q
def demand (m H Q R : PTm n) := succ (budget m H Q*pw R m)

def pick (A Z m R i : PTm n) := selected Z m (entry A i) one R
def pairedAt (A Z m R i : PTm n) := lt (pick A Z m R i) m ⋏
  distanceBounded (entry A i) (entry Z (pick A Z m R i)) one R
def paired (A Z m R : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  pairedAt (Syn.shift A) (Syn.shift Z) (Syn.shift m) (Syn.shift R) (var 0))

ipra_subst polynomial
ipra_subst roots
ipra_subst budget
ipra_subst demand
ipra_subst pick
ipra_subst pairedAt
ipra_subst paired [Syn.subst_shift,Syn.shift_subst]

theorem small_product (A m H Q D R S i : PTm n) (h : Γ ⊢[PRAAx] generator A m H Q D R)
    (hm : Γ ⊢[PRAAx] le one m) (hR : Γ ⊢[PRAAx] le one R)
    (pay : Γ ⊢[PRAAx] le (demand m H Q R) D) (mesh : Γ ⊢[PRAAx] le (demand m H Q R) S)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
      bounded (product (roots A m S) m (entry A i)) (pw one m) (pw R m) := by
  have ref := residual A m H Q D R i h hi
  unfold generator at h
  ipra_rcases h as ⟨ha,hH,hQ,b,sep,p,ok,hD⟩
  ipra_specialize b at i as a with [hi] using [images]
  have hT : Γ ⊢[PRAAx] le one (demand m H Q R) := Common.one_le_succ _
  have hS := le_trans hT mesh
  have len : Γ ⊢[PRAAx] length (polynomial A m) ≐ succ m := monic_length _ _ _
  have head : Γ ⊢[PRAAx] entry (polynomial A m) zero ≐ qone := monic_head _ _ _
  have e := samples_coefficient_error (polynomial A m) m S len head hm hS
  have t := GaussianRationalAllCoefficientPerturbation.evaluation_bound
    (reconstruct (roots A m S) m m) (polynomial A m) (entry A i) m H one S
    (reconstruct_length _ _ _) len hH hS e a
  have small := GaussianRationalDistanceOrder.norm_from_distance_same hT
    (GaussianRationalDistanceOrder.distance_radius_mono_den hT mesh t)
    (GaussianCoefficientNameBounds.bounded_radius_mono_den hT pay ref)
  have r := GaussianCoefficientNameBounds.bounded_radius_mono _ (budget m H Q) _ one (pw R m)
    hT (pw_one_le hR m) (le_congr (.eqRefl _) (one_mul _).eqSymm (le_succ_self _)) small
  exact GaussianRationalReciprocal.bound_congr (product_evaluation _ _ _)
    (GaussianPolynomialPerturbation.one_power m).eqSymm (.eqRefl _) r

theorem all_paired (A m H Q D R S : PTm n) (h : Γ ⊢[PRAAx] generator A m H Q D R)
    (hm : Γ ⊢[PRAAx] le one m) (hR : Γ ⊢[PRAAx] le one R)
    (pay : Γ ⊢[PRAAx] le (demand m H Q R) D) (mesh : Γ ⊢[PRAAx] le (demand m H Q R) S) :
    Γ ⊢[PRAAx] paired A (roots A m S) m R := by
  unfold paired
  ipra_enter [hi] with [h,hm,hR,pay,mesh]
  have small := small_product _ _ _ _ _ _ _ _ h hm hR pay mesh hi
  exact .andI (selected_range _ _ _ _ _ hm hR small) (selected_distance _ _ _ _ _ hm hR small)

#print axioms small_product
#print axioms all_paired

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProduct
