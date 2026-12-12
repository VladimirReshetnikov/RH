import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeValueSchedule

/-! A native Gaussian point name for the origin-normalized Fourier value
at every rational point of the chosen damped Jacobi chart. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeValueName

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone subst_reciprocal)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open TerminalVacuumJacobiCofinal (head)
open TerminalVacuumJacobiNormalizedGaugeCofinal (cost)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiGaugeDecay (rowCap subst_rowCap)
open TerminalVacuumJacobiGaugeCofinal (clock)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow subst_holomorphicData)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock subst_tailClock)
open TerminalVacuumJacobiOriginSchedule (subst_lowerDenominator)
open TerminalVacuumJacobiSnapshotWindow (subst_numerator subst_denominator)
open TerminalVacuumJacobiGaugeValueSchedule (cutoff originCutoff coefficient phase gaussian observation observations_close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_phaseFloor {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (phaseFloor n) = phaseFloor m := by
  simp [phaseFloor,TerminalVacuumJacobiOriginFloor.phaseClock,subst_phasePrecisionFloor,
    subst_binaryLength,productBudget]

ipra_subst head [pw]
ipra_subst cost [TerminalVacuumJacobiNormalizedGaugeCofinal.inverseCap,
  TerminalVacuumJacobiOriginApartUniform.cap,TerminalVacuumJacobiGaugeBound.cap,subst_rowCap,pw]
namespace GaugeSubst
ipra_subst TerminalVacuumJacobiGaugeCofinal.head [subst_rowCap]
ipra_subst TerminalVacuumJacobiGaugeCofinal.clock [TerminalVacuumJacobiGaugeCofinal.subst_rowBudget]
end GaugeSubst
ipra_subst cutoff [GaugeSubst.subst_head]
ipra_subst originCutoff
ipra_subst TerminalVacuumJacobiFullCofinal.clock [TerminalVacuumJacobiObservationRate.subst_rowBudget,
  TerminalVacuumJacobiSnapshotWindow.subst_rowBudget]
ipra_subst coefficient [GaugeSubst.subst_clock]
ipra_subst TerminalVacuumJacobiNormalizer.gaussianClock
ipra_subst phase [subst_phaseFloor]
ipra_subst gaussian
ipra_subst TerminalVacuumJacobiWindow.window [TerminalVacuumJacobiWindow.subst_data,subst_sum]
ipra_subst TerminalVacuumJacobiOrigin.normalizer [ZT.subst_ofNat]
ipra_subst TerminalVacuumJacobiNormalizedLaw.scale
ipra_subst holomorphicWindow [subst_sum]
ipra_subst holomorphicValue
ipra_subst observation

def data (N d H : PTm n) (a b : ZT n) :=
  pairT (pairT (pairT N d) H) (pairT (pairT a.pos a.neg) (pairT b.pos b.neg))

@[simp] theorem subst_data {m : ℕ} (σ : Fin n → PTm m) (N d H : PTm n) (a b : ZT n) :
    Syn.subst σ (data N d H a b) = data (Syn.subst σ N) (Syn.subst σ d)
      (Syn.subst σ H) (a.subst σ) (b.subst σ) := by
  simp only [data,subst_pairT,ZT.subst]

private def fromData (j x : PTm n) :=
  let y := fstT x
  let nd := fstT y
  let H := sndT y
  let a := fstT (sndT x)
  let b := sndT (sndT x)
  observation (fstT nd) (sndT nd) H (unit j) ⟨fstT a,sndT a⟩ ⟨fstT b,sndT b⟩

@[simp] private theorem subst_fromData {m : ℕ} (σ : Fin n → PTm m) (j x : PTm n) :
    Syn.subst σ (fromData j x) = fromData (Syn.subst σ j) (Syn.subst σ x) := by
  simp only [fromData,subst_observation,subst_unit,ZT.subst,subst_fstT,subst_sndT]

def nameF : PR 2 := PTm.toPR (fromData (var 0) (var 1) : PTm 2)

theorem name_at (j N d H : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ap2 nameF j (data N d H a b) ≐ observation N d H (unit j) a b := by
  let x := data N d H a b
  have read : Γ ⊢[PRAAx] ap2 nameF j x ≐ fromData j x := by
    simpa only [nameF, ap2, subst_fromData, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (toPR_eq (Γ := Γ) (fromData (var 0) (var 1) : PTm 2) ![j,x])
  refine read.eqTrans ?_
  change Γ ⊢[PRAAx] observation (fstT (fstT (fstT x))) (sndT (fstT (fstT x)))
    (sndT (fstT x)) (unit j)
    ⟨fstT (fstT (sndT x)),sndT (fstT (sndT x))⟩ ⟨fstT (sndT (sndT x)),sndT (sndT (sndT x))⟩ ≐ _
  ipra_congr (observation (var 0) (var 1) (var 2) (var 3) ⟨var 4,var 5⟩ ⟨var 6,var 7⟩ : PTm 8)
    with [(by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data]),
      (by ipra_pair_simp using [x,data]),.eqRefl _,
      (by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data]),
      (by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data])]
    using [subst_observation, ZT.subst]

private theorem dyadic_ordered (N d H s t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] distanceBounded (observation N d H (unit s) a b) (observation N d H (unit t) a b)
      (unit s+unit t) (unit s*unit t) := by
  have hs := unit_positive (Γ := Γ) s
  have ht := unit_positive (Γ := Γ) t
  have core := observations_close N d H (unit s) (unit t) (unit s) a b hN hd hs (le_refl _) (unit_monotone h)
  exact distance_radius_mono _ _ _ _ _ _ hs (Common.one_le_mul _ _ hs ht) (by ipra_le!) core

private theorem dyadic_bound (N d H s t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded (observation N d H (unit s) a b) (observation N d H (unit t) a b)
      (unit s+unit t) (unit s*unit t) :=
  .orE (le_total s t)
    (dyadic_ordered N d H s t a b hN.wk hd.wk Prf.hyp0)
    (distance_congr (.eqRefl _) (.eqRefl _) (add_comm _ _) (mul_comm _ _)
      (distance_symmetric _ _ _ _ (Common.one_le_mul _ _ (unit_positive t) (unit_positive s))
        (dyadic_ordered N d H t s a b hN.wk hd.wk Prf.hyp0)))

/-- The literal evaluator meets the native point-name Cauchy predicate. -/
theorem point_name (N d H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN nameF (data N d H a b) := by
  unfold pointCN
  ipra_enter with [hN,hd] using [subst_data,subst_unit,subst_ap2]
  let sh := fun (t : PTm n) => Syn.shift (Syn.shift t)
  let w := fun (z : ZT n) => (z.subst (fun i => var i.succ)).subst (fun i => var i.succ)
  exact distance_congr (name_at (var 1) (sh N) (sh d) (sh H) (w a) (w b)).eqSymm
    (name_at (var 0) (sh N) (sh d) (sh H) (w a) (w b)).eqSymm (.eqRefl _) (.eqRefl _)
    (dyadic_bound (sh N) (sh d) (sh H) (var 1) (var 0) (w a) (w b) hN hd)

#print axioms point_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeValueName
