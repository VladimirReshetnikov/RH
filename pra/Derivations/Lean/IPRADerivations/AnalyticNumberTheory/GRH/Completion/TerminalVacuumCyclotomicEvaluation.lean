import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPowers
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! At a unit-labelled observation of the cyclotomic generator, the
native Horner program reads the finite power basis at the same phase
used in the relative trace and zeta-coordinate observations. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum powerSum)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerExpansion (term_body_at)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalVacuumCyclotomicPowers (generator subst_generator clock subst_clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeffBody : PTm 2 := coefficient (fstT (var 1)) (sndT (var 1)) (var 0)

def data (C N p P a : PTm n) := pairT (pairT C N) (pairT p (pairT P a))

def term (C N p P a i : PTm n) := qmul (coefficient C N i) (TerminalVacuumCyclotomicPowers.observed p P a i)

def body : PTm 2 :=
  let list := fstT (var 1)
  let phase := sndT (var 1)
  term (fstT list) (sndT list) (fstT phase) (fstT (sndT phase)) (sndT (sndT phase)) (var 0)

def observed (C N p P a : PTm n) := sum body (succ N) (data C N p P a)

ipra_subst data
ipra_subst term [subst_coefficient,TerminalVacuumCyclotomicPowers.subst_observed]
ipra_subst observed [GaussianRationalFiniteSum.subst_sum,subst_data]

/-- Read the original coefficient used in a power-basis term. -/
theorem coefficient_at (C N i : PTm n) :
    Γ ⊢[PRAAx] inst2 coeffBody i (pairT C N) ≐ coefficient C N i := by
  simp only [coeffBody,inst2,subst_coefficient,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (coefficient (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair C N,snd_pair C N,.eqRefl i] using [subst_coefficient]

theorem body_at (C N p P a i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data C N p P a) ≐ term C N p P a i := by
  simp only [body,inst2,subst_term,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have left := fst_pair (Γ := Γ) (pairT C N) (pairT p (pairT P a))
  have right := snd_pair (Γ := Γ) (pairT C N) (pairT p (pairT P a))
  have labels := (congrSnd right).eqTrans (snd_pair p (pairT P a))
  ipra_congr (term (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst left).eqTrans (fst_pair C N),(congrSnd left).eqTrans (snd_pair C N),
      (congrFst right).eqTrans (fst_pair p (pairT P a)),(congrFst labels).eqTrans (fst_pair P a),
      (congrSnd labels).eqTrans (snd_pair P a),.eqRefl i] using [subst_term]

/-- The error for the entire evaluated polynomial is bounded by one
power error per original coefficient, at the same root observation. -/
theorem evaluate_distance (C N p P a A t : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ N) (hP : Γ ⊢[PRAAx] le one P)
    (hp : Γ ⊢[PRAAx] le (clock N t) p)
    (caps : Γ ⊢[PRAAx] summandsBounded coeffBody (succ N) (pairT C N) A one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C (generator p P a)) (observed C N p P a) (succ N*A) (unit t) := by
  have read := evaluate_power_sum (Γ := Γ) C N (generator p P a) hlen
  refine distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist A (unit t) [hi] with [hP,hp,caps] using [powerSum,observed,subst_data,
    GaussianRationalPowerExpansion.subst_data,subst_generator,subst_clock,subst_summandsBounded,
    GaussianCoefficientNameBounds.subst_unit,one]
  let S (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (S N)) :: Γ.map Fm.shift
  have weight := summand_bound_at coeffBody (succ (S N)) (pairT (S C) (S N)) (S A) one i caps hi
  have coefficientBound := GaussianRationalReciprocal.bound_congr
    (coefficient_at (Γ := Δ) (S C) (S N) i) (.eqRefl _) (.eqRefl _) weight
  have mono := TerminalVacuumCyclotomicPowers.uniform_at (S p) (S P) (S a) i (S N) (S t) hP
    (Order.le_of_lt_succ hi) hp
  exact distance_congr (term_body_at (S C) (S N) (generator (S p) (S P) (S a)) i).eqSymm
    (body_at (S C) (S N) (S p) (S P) (S a) i).eqSymm (Common.mul_one_right (S A)) (.eqRefl _)
    (distance_mul_left_one (unit_positive (S t)) coefficientBound mono)

#print axioms evaluate_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicEvaluation
