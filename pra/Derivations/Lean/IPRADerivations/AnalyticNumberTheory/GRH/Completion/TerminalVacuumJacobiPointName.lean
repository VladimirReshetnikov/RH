import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiScheduled

/-! The computed normalized CM Jacobi series is a native Gaussian point
name at every rational period coordinate. Its program stores precisely
the literal original finite windows of the preceding estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiPointName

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
open TerminalVacuumJacobiNormalizedCofinal (cost)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock subst_tailClock)
open TerminalVacuumJacobiOriginSchedule (subst_lowerDenominator)
open TerminalVacuumJacobiSnapshotWindow (subst_numerator subst_denominator)
open TerminalVacuumJacobiScheduled (tail coefficient phase gaussian observation observations_close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_phaseFloor {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (phaseFloor n) = phaseFloor m := by
  simp [phaseFloor,TerminalVacuumJacobiOriginFloor.phaseClock,subst_phasePrecisionFloor,
    subst_binaryLength,productBudget]

ipra_subst head [pw]
ipra_subst cost [TerminalVacuumJacobiNormalizedCofinal.inverseCap,
  TerminalVacuumJacobiNormalizedCofinal.windowCap,TerminalVacuumJacobiOriginApartUniform.cap,
  TerminalVacuumJacobiWindowBound.cap,TerminalVacuumJacobiWindowBound.subst_rowCap,pw]
ipra_subst tail
ipra_subst TerminalVacuumJacobiFullCofinal.clock [TerminalVacuumJacobiObservationRate.subst_rowBudget,
  TerminalVacuumJacobiSnapshotWindow.subst_rowBudget]
ipra_subst coefficient
ipra_subst TerminalVacuumJacobiNormalizer.gaussianClock
open TerminalVacuumJacobiNormalizedLaw (inverseBudget)
ipra_subst inverseBudget
private theorem subst_lattice_clock {m : ℕ} (σ : Fin n → PTm m) (c d K E : PTm n) :
    Syn.subst σ (TerminalVacuumJacobiNormalizedLaw.clock c d K E) =
      TerminalVacuumJacobiNormalizedLaw.clock (Syn.subst σ c) (Syn.subst σ d) (Syn.subst σ K) (Syn.subst σ E) := by
  simp [TerminalVacuumJacobiNormalizedLaw.clock,subst_phasePrecisionFloor,subst_binaryLength,
    subst_inverseBudget,TerminalVacuumJacobiLatticeRows.subst_rowBudget]
ipra_subst phase [subst_phaseFloor,subst_lattice_clock]
ipra_subst gaussian
ipra_subst TerminalVacuumJacobiWindow.window [TerminalVacuumJacobiWindow.subst_data,subst_sum]
ipra_subst TerminalVacuumJacobiOrigin.normalizer [ZT.subst_ofNat]
ipra_subst TerminalVacuumJacobiNormalizedLaw.scale
ipra_subst TerminalVacuumJacobiNormalizedLaw.value
ipra_subst observation

def data (N d : PTm n) (a b : ZT n) :=
  pairT (pairT N d) (pairT (pairT a.pos a.neg) (pairT b.pos b.neg))

@[simp] theorem subst_data {m : ℕ} (σ : Fin n → PTm m) (N d : PTm n) (a b : ZT n) :
    Syn.subst σ (data N d a b) = data (Syn.subst σ N) (Syn.subst σ d) (a.subst σ) (b.subst σ) := by
  simp only [data,subst_pairT,ZT.subst]

private def fromData (j x : PTm n) :=
  let y := fstT x
  let a := fstT (sndT x)
  let b := sndT (sndT x)
  observation (fstT y) (sndT y) (unit j) ⟨fstT a,sndT a⟩ ⟨fstT b,sndT b⟩

@[simp] private theorem subst_fromData {m : ℕ} (σ : Fin n → PTm m) (j x : PTm n) :
    Syn.subst σ (fromData j x) = fromData (Syn.subst σ j) (Syn.subst σ x) := by
  simp only [fromData,subst_observation,subst_unit,ZT.subst,subst_fstT,subst_sndT]

def nameF : PR 2 := PTm.toPR (fromData (var 0) (var 1) : PTm 2)

theorem name_at (j N d : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ap2 nameF j (data N d a b) ≐ observation N d (unit j) a b := by
  let x := data N d a b
  have read : Γ ⊢[PRAAx] ap2 nameF j x ≐ fromData j x := by
    simpa only [nameF, ap2, subst_fromData, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (toPR_eq (Γ := Γ) (fromData (var 0) (var 1) : PTm 2) ![j,x])
  refine read.eqTrans ?_
  change Γ ⊢[PRAAx] observation (fstT (fstT x)) (sndT (fstT x)) (unit j)
    ⟨fstT (fstT (sndT x)),sndT (fstT (sndT x))⟩ ⟨fstT (sndT (sndT x)),sndT (sndT (sndT x))⟩ ≐ _
  ipra_congr (observation (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ : PTm 7)
    with [(by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data]),.eqRefl _,
      (by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data]),
      (by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data])]
    using [subst_observation, ZT.subst]

private theorem dyadic_ordered (N d s t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] distanceBounded (observation N d (unit s) a b) (observation N d (unit t) a b)
      (unit s+unit t) (unit s*unit t) := by
  have hs := unit_positive (Γ := Γ) s
  have ht := unit_positive (Γ := Γ) t
  have core := observations_close N d (unit s) (unit t) (unit s) zero a b hN hd hs (le_refl _) (unit_monotone h)
  exact distance_radius_mono _ _ _ _ _ _ hs (Common.one_le_mul _ _ hs ht) (by ipra_le!) core

private theorem dyadic_bound (N d s t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded (observation N d (unit s) a b) (observation N d (unit t) a b)
      (unit s+unit t) (unit s*unit t) :=
  .orE (le_total s t)
    (dyadic_ordered N d s t a b hN.wk hd.wk Prf.hyp0)
    (distance_congr (.eqRefl _) (.eqRefl _) (add_comm _ _) (mul_comm _ _)
      (distance_symmetric _ _ _ _ (Common.one_le_mul _ _ (unit_positive t) (unit_positive s))
        (dyadic_ordered N d t s a b hN.wk hd.wk Prf.hyp0)))

/-- The literal evaluator meets the native point-name Cauchy predicate. -/
theorem point_name (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN nameF (data N d a b) := by
  unfold pointCN
  ipra_enter with [hN,hd] using [subst_data,subst_unit,subst_ap2]
  let sh := fun (t : PTm n) => Syn.shift (Syn.shift t)
  let w := fun (z : ZT n) => (z.subst (fun i => var i.succ)).subst (fun i => var i.succ)
  exact distance_congr (name_at (var 1) (sh N) (sh d) (w a) (w b)).eqSymm
    (name_at (var 0) (sh N) (sh d) (w a) (w b)).eqSymm (.eqRefl _) (.eqRefl _)
    (dyadic_bound (sh N) (sh d) (var 1) (var 0) (w a) (w b) hN hd)

/-- Every observation of the native point name at the origin is one. -/
theorem name_at_origin (j d : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] ap2 nameF j (data one d (ZT.ofNat zero) (ZT.ofNat zero)) ≐ qone :=
  (name_at j one d _ _).eqTrans (TerminalVacuumJacobiScheduled.at_origin d (unit j) hd)

#print axioms point_name
#print axioms name_at_origin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiPointName
