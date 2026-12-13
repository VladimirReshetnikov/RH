import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSurvey
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSchedule

/-! Transfer the height and separation of the generator images used
in the Gram estimate to finer observations with the same embedding
labels. The displacement threshold uses only the original bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_radius_mono_den norm_from_distance_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSeparatedDeflation (separation separationFrom separated_at)
open TerminalGeneratorGap (divisor transport)
open TerminalGeneratorHankel (images)
open TerminalTraceGenerator (pure pure_at)
open TerminalTraceClock (comparison)
open TerminalGeneratorSchedule (traces)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone_bounded)
open GaussianRationalSyntheticDivision (qone)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)

def labels (A B m R : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  distanceBounded (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0)) one (Syn.shift R))

def resolution (m H Q : PTm n) :=
  succ (two*Q) + TerminalTraceClock.denominator m (one+H) one

ipra_subst labels [Syn.subst_shift,Syn.shift_subst]
ipra_subst resolution

theorem labelled_gap (A B m Q R : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hQ : Γ ⊢[PRAAx] le one Q) (sep : Γ ⊢[PRAAx] separation A Q)
    (late : Γ ⊢[PRAAx] lt (two*Q) R) (h : Γ ⊢[PRAAx] labels A B m R) :
    Γ ⊢[PRAAx] separation B (divisor Q) := by
  unfold separation separationFrom
  ipra_enter [hj,hij] with [ha,hb,hQ,sep,late,h]
  ipra_scope [i,j] sh Δ
  have b := lt_congr (.eqRefl _) hb hj
  have a := le_trans hij (le_of_lt b)
  have g := separated_at _ _ _ _ sep (lt_congr (.eqRefl _) ha.eqSymm b) hij
  ipra_specialize h at j as u with [b] using [labels]
  ipra_specialize h at i as v with [a] using [labels]
  exact transport _ _ _ _ _ _ hQ late g u v

theorem labelled_height (A B m H R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (b : Γ ⊢[PRAAx] images A m H) (h : Γ ⊢[PRAAx] labels A B m R) :
    Γ ⊢[PRAAx] images B m (one+H) := by
  unfold images
  ipra_enter [hi] with [hR,b,h]
  ipra_scope i sh Δ
  ipra_specialize b at i as a with [hi] using [images]
  ipra_specialize h at i as e with [hi] using [labels]
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) hR (distance_symmetric _ _ _ _ hR e)) a

theorem labelled_samples (A B m H Q : PTm n)
    (b : Γ ⊢[PRAAx] images A m H) (h : Γ ⊢[PRAAx] labels A B m (resolution m H Q)) :
    Γ ⊢[PRAAx] TerminalTraceSamples.close (pure A m) (pure B m) m (one+H) one
      (TerminalTraceClock.denominator m (one+H) one) := by
  have p : Γ ⊢[PRAAx] le (TerminalTraceClock.denominator m (one+H) one) (resolution m H Q) :=
    le_add_left _ _
  have hC := le_trans (Common.one_le_succ _) p
  have r := labelled_height _ _ _ _ _ hC b h
  unfold TerminalTraceSamples.close
  ipra_enter [hi] with [b,h,r,p]
  ipra_scope i sh Δ shifting [A,B,m,H,Q]
  ipra_specialize b at i as a with [hi] using [images]
  ipra_specialize r at i as c with [hi] using [images]
  ipra_specialize h at i as e with [hi] using [labels]
  ipra_rw [pure_at A' m' i hi,pure_at B' m' i hi] using [TerminalTraceSamples.subst_near]
  unfold TerminalTraceSamples.near
  ipra_rw [fst_pair (entry A' i) qone,snd_pair (entry A' i) qone,
    fst_pair (entry B' i) qone,snd_pair (entry B' i) qone]
  have d : Δ ⊢[PRAAx] le one (TerminalTraceClock.denominator m' (one+H') one) :=
    Common.one_le_succ _
  exact .andI (bounded_radius_mono_one (le_add_left _ one) a) (.andI c (.andI qone_bounded
    (.andI (distance_radius_mono_den d p e)
      (GaussianRationalDistanceOrder.distance_radius_mono_same d (zero_le _) (distance_refl_zero _ _ d)))))

#print axioms labelled_gap
#print axioms labelled_height
#print axioms labelled_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
