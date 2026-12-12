import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionProgram

/-! The backward demand decreases along the real path. Consequently
every translated chart of the correction uses at most its original
degree, and one final precision floor funds every change of centre. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon subst_horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ActualScheduleAssembly (onSchedule scheduledDemand initialDemand)
open ActualScheduleClock (degreeProgram demand)
open ChartRecentringGuard (constantCap capAt constant_cap_at subst_capAt)
open FinitePolePilotChain (diskCap)
open RHContourCorrectionProgram (program radius strong step terminal read)
open ScheduleGuardsHorizon (final_le_horizon horizon_antitone horizon_at_step degree_succ_quo)
open WideCapAssembly (wideGermInputs)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem degree_mono (s t k p x : PTm n)
    (hk : Γ ⊢[PRAAx] le (num 5) k) (ord : Γ ⊢[PRAAx] le k p) :
    Γ ⊢[PRAAx] le (inst3 degreeProgram s k x) (inst3 degreeProgram t p x) :=
  Order.le_of_lt_succ (le_congr (degree_succ_quo s k x hk).eqSymm
    (degree_succ_quo t p x (le_trans hk ord)).eqSymm (Division.quo_mono (.eqRefl _) ord))

variable (G : PTm 3) (Q D c : PTm 1) (extra : PTm 3)

theorem stage (T P x A B t : PTm n)
    (hQ : Γ ⊢[PRAAx] length (inst1 Q x) ≐ succ (inst1 D x))
    (outer : Γ ⊢[PRAAx] diskCap (inst1 Q x) (T+num 128) one A one)
    (funded : Γ ⊢[PRAAx] le (RHContourCorrectionProgram.floor A) P)
    (size : Γ ⊢[PRAAx] radius B A ≐ capAt c x)
    (hD : Γ ⊢[PRAAx] inst3 degreeProgram zero (initialDemand (constantCap c) extra T P x) x ≐
      inst1 D x)
    (ht : Γ ⊢[PRAAx] lt t T) :
    let H := demand (constantCap c) extra
    let k := horizon H T P (succ t) x
    (Γ ⊢[PRAAx] strong G H t k x B) →
    (Γ ⊢[PRAAx] wideGermInputs (program G Q D) (constantCap c) H t k x) := by
  intro H k model
  have hP : Γ ⊢[PRAAx] le (num 5) P := by ipra_le! with [funded] using [RHContourCorrectionProgram.floor]
  have next : Γ ⊢[PRAAx] le P k := final_le_horizon _ _ _ _ _ _
  have lower := final_le_horizon (Γ := Γ) (constantCap c) extra T P t x
  have upper := horizon_antitone (Γ := Γ) (constantCap c) extra T P x zero t (zero_le _)
  have earlier := degree_mono t zero _ _ x (le_trans hP lower) upper
  have change := horizon_at_step H T P t x ht
  exact step G Q D (constantCap c) extra T t k x _ _ ht hQ outer (le_trans funded next)
    (le_congr (congrInst3 degreeProgram (.eqRefl _) change (.eqRefl _)) hD earlier)
    (by rw [constant_cap_at]; exact size) model

theorem stages (T P x A B : PTm n)
    (hQ : Γ ⊢[PRAAx] length (inst1 Q x) ≐ succ (inst1 D x))
    (outer : Γ ⊢[PRAAx] diskCap (inst1 Q x) (T+num 128) one A one)
    (funded : Γ ⊢[PRAAx] le (RHContourCorrectionProgram.floor A) P)
    (size : Γ ⊢[PRAAx] radius B A ≐ capAt c x)
    (hD : Γ ⊢[PRAAx] inst3 degreeProgram zero (initialDemand (constantCap c) extra T P x) x ≐
      inst1 D x)
    (model : Γ ⊢[PRAAx] onSchedule T (strong G (demand (constantCap c) extra) (var 0)
      (scheduledDemand (constantCap c) extra T P x) (Syn.shift x) (Syn.shift B))) :
    Γ ⊢[PRAAx] onSchedule T (wideGermInputs (program G Q D) (constantCap c)
      (demand (constantCap c) extra) (var 0) (scheduledDemand (constantCap c) extra T P x)
      (Syn.shift x)) := by
  unfold onSchedule
  ipra_enter [ht] with [hQ,outer,funded,size,hD]
    using [subst_length,subst_horizon,subst_capAt,initialDemand]
  ipra_scope t sh Δ shifting [T,P,x]
  exact stage G Q D c extra T' P' x' _ _ t hQ outer funded size hD ht (model.allOpen.wk.impE ht)

theorem last (T P x A B : PTm n)
    (hQ : Γ ⊢[PRAAx] length (inst1 Q x) ≐ succ (inst1 D x))
    (outer : Γ ⊢[PRAAx] diskCap (inst1 Q x) (T+num 128) one A one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hD : Γ ⊢[PRAAx] inst3 degreeProgram zero (initialDemand (constantCap c) extra T P x) x ≐ inst1 D x)
    (len : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (small : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one) :
    let R := inst3 (program G Q D) T P x
    let d := inst3 degreeProgram T P x
    Γ ⊢[PRAAx] length R ≐ succ d ⋏ canonicalCoefficients R d (succ d) ⋏
      diskCap R (num 4) one (radius B A) one := by
  simp only [read]
  exact terminal _ _ _ _ _ _ _ len small hQ
    (le_congr (.eqRefl _) hD (degree_mono T zero _ _ x hP
      (final_le_horizon (constantCap c) extra T P zero x))) outer

#print axioms stage
#print axioms stages
#print axioms last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionSchedule
