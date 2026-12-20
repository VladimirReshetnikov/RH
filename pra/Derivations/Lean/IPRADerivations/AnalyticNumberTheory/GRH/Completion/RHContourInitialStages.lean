import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialDiskPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryStages
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListLengths
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuerySeed

/-! Choose the real split stage after the initial demand is known.
The cost of rounding the resulting root sums is linear in that stage.
A floor independent of the demand pays its bit length. -/

set_option autoImplicit false
set_option maxHeartbeats 860000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialStages

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open RHContourInitialDiskPoint (cost)
open RHContourInitialVariation (rate size)
open RHContourListLengths (slope all_roots clock)
open RHContourMellinModel (regular)
open RHContourQueryStages (budget linear guards paid_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stage (q d J t m : PTm n) := t+budget q d J m

def amount (q d J u F : PTm n) :=
  cost (regular q J u (unit u)) (twistedRoots q d J u) F

def factor (q d J F : PTm n) :=
  num 8*F+num 96*(F*F)*(F*F)*(slope q d J+one)

def ceiling (q d J t : PTm n) := t+budget q d J zero+num 120

def floor (q d J t F : PTm n) := RHContourInitialLevel.floor q (factor q d J F*ceiling q d J t)

ipra_subst stage
ipra_subst amount [RHContourQuerySeed.subst_regular]
ipra_subst factor
ipra_subst ceiling
ipra_subst floor

theorem positive (q d J t m : PTm n) : Γ ⊢[PRAAx] le one (stage q d J t m) :=
  le_trans (Common.one_le_succ _)
    (le_trans (le_trans (le_trans (le_add_right _ _) (le_add_right _ _))
      (le_trans (le_add_right _ _) (le_add_right _ _))) (le_add_left _ _))

theorem ready (q d J t m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le (num 6) m) :
    let u := stage q d J t m
    Γ ⊢[PRAAx] le t u ⋏ guards q d J u (unit u) m := by
  intro u
  exact .andI (le_add_right _ _) (paid_at q d J m u (le_add_left _ _)
    (clock q J u hq (positive _ _ _ _ _)).andE₁ hm)

private theorem cost_le (Ru Rt F S u : PTm n)
    (hu : Γ ⊢[PRAAx] le one u) (h : Γ ⊢[PRAAx] le (length Ru+length Rt) (S*u)) :
    Γ ⊢[PRAAx] le (cost Ru Rt F) ((num 8*F+num 96*(F*F)*(F*F)*(S+one))*u) := by
  let a := num 96*(F*F)*(F*F)
  ipra_le! with [mul_le_mul_left a h,mul_le_mul_left (num 8*F+a) hu] using [cost,rate,size,a]

theorem amount_le (q d J u F : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le (amount q d J u F) (factor q d J F*u) :=
  cost_le _ _ _ _ _ hu (all_roots q d J u hq hu)

theorem stage_le (q d J t m p : PTm n) (hm : Γ ⊢[PRAAx] le m (num 12*p)) :
    Γ ⊢[PRAAx] le (stage q d J t m) (ceiling q d J t*unit p) := by
  have up : Γ ⊢[PRAAx] le (stage q d J t m) (ceiling q d J t*succ p) := by
    have e := linear (Γ := Γ) q d J zero m
    ipra_rw [zero_add] at e
    unfold stage
    ipra_rw [e]
    ipra_le! with [hm] using [ceiling]
  exact le_trans up (mul_le_mul_left _ (RationalClosure.succ_le_two_pow _))

theorem paid (q d J t F m p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le m (num 12*p)) (hf : Γ ⊢[PRAAx] le (floor q d J t F) p) :
    Γ ⊢[PRAAx] le (RHContourInitialLevel.floor q (amount q d J (stage q d J t m) F)) (num 4*p) := by
  let M := factor q d J F*ceiling q d J t
  have ha := amount_le q d J (stage q d J t m) F hq (positive _ _ _ _ _)
  have hu := mul_le_mul_left (factor q d J F) (stage_le q d J t m p hm)
  have high := le_trans ha (le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm hu)
  have large : Γ ⊢[PRAAx] le (amount q d J (stage q d J t m) F) (unit (binaryLength M+p)) :=
    le_trans high (le_congr (.eqRefl _) (pw_add two _ _).eqSymm
      (mul_le_mul_right _ (binary_length_correct _).andE₁))
  ipra_le! with [hf,binary_length_le_of_unit _ _ large] using [floor,RHContourInitialLevel.floor,M]

#print axioms ready
#print axioms amount_le
#print axioms stage_le
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialStages
