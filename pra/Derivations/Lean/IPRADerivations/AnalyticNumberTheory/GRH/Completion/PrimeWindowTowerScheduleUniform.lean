import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalClassSum

/-!
# Bounds that are uniform over the vertices of a mesh

Several floors of `PrimeWindowTowerPrincipalClassSum.class_sum_through_log_derivatives` depend on
the vertex `(a, j)` of the mesh: the stage of the principal table, the phase precision and the
weight clock. This module replaces each of them by a term that does not contain the vertex.

* `uniform f N xs` is `Σ_{i<N} f(i, xs)` for a term `f` in `k+1` variables and `k` parameters
  `xs`; `term_le_uniform`: `f(i, xs) ≤ uniform f N xs` for `i < N`.
* `box f A B xs` is `Σ_{a<A} Σ_{j<B} f(j, a, xs)`; `term_le_box`: `f(j, a, xs) ≤ box f A B xs`
  for `a < A` and `j < B`.
* `subst_queryStage`, `subst_witnessLength`, `subst_phaseFloor`, `subst_weightFloor`:
  substitution commutes with the four vertex-dependent floors.
* `stageBound`, `phaseBound`, `weightBound`: the sums over all vertices `a ≤ 3·b`, `j < 2·b·H` of
  the floors at the vertex and at the forward vertex `(a·D+b, j·D)` of the mesh `b·D`, with
  `query_stage_le`, `forward_stage_le`, `phase_floor_le`, `forward_phase_le`, `weight_floor_le`,
  `forward_weight_le`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerScheduleUniform

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open PrincipalPrescribedCofinalComparison (phaseFloor shell weightFloor)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorStageAgreement (firstStage observationStage pairCost queryStage)
open PrimeWindowTowerPrincipalValue (referenceIndex witnessLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Sums over one index and over two indices -/

/-- The term `f` in the variables `0` (the index) and `1, …, k` (the parameters) as a term in the
index and one packed parameter. -/
def body {k : ℕ} (f : PTm (k+1)) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (fun i : Fin k => at1 (projections k i) (var 1))) f

/-- `Σ_{i<N} f(i, xs)`. -/
def uniform {k : ℕ} (f : PTm (k+1)) (N : PTm n) (xs : Fin k → PTm n) : PTm n :=
  ap2 (sumF (body f)) N (pack xs)

theorem subst_uniform {k m : ℕ} (σ : Fin n → PTm m) (f : PTm (k+1)) (N : PTm n)
    (xs : Fin k → PTm n) :
    Syn.subst σ (uniform f N xs) = uniform f (Syn.subst σ N) (fun i => Syn.subst σ (xs i)) := by
  simp only [uniform, subst_ap2, subst_pack]

/-- **A term is at most its sum.** `f(i, xs) ≤ Σ_{i<N} f(i, xs)` for `i < N`. -/
theorem term_le_uniform {k : ℕ} (f : PTm (k+1)) (i N : PTm n) (xs : Fin k → PTm n)
    (h : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (Syn.subst (Matrix.vecCons i xs) f) (uniform f N xs) := by
  have shape : inst2 (body f) i (pack xs) =
      Syn.subst (Matrix.vecCons i (fun j : Fin k => at1 (projections k j) (pack xs))) f := by
    simp only [inst2, body, Syn.subst_subst]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · rfl
    · simp only [Matrix.cons_val_succ, at1_subst, Syn.subst_var, Matrix.cons_val_one,
        Matrix.cons_val_zero]
  have same : Γ ⊢[PRAAx]
      Syn.subst (Matrix.vecCons i (fun j : Fin k => at1 (projections k j) (pack xs))) f ≐
        Syn.subst (Matrix.vecCons i xs) f := by
    refine Prf.eqCongr f (fun j => ?_)
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact .eqRefl i
    · exact projections_pack xs j'
  have bound := sum_term_le (Γ := Γ) (body f) (x := pack xs) h
  rw [shape] at bound
  exact le_congr same (.eqRefl _) bound

/-- The inner sum of `box`: the variables are `0 = a`, `1 = B`, then the parameters. -/
def inner {k : ℕ} (f : PTm (k+2)) : PTm (k+2) :=
  uniform f (var 1) (Matrix.vecCons (var 0) (fun i : Fin k => var i.succ.succ))

/-- `Σ_{a<A} Σ_{j<B} f(j, a, xs)`: in `f` the variable `0` is `j`, the variable `1` is `a`. -/
def box {k : ℕ} (f : PTm (k+2)) (A B : PTm n) (xs : Fin k → PTm n) : PTm n :=
  uniform (inner f) A (Matrix.vecCons B xs)

/-- **A term is at most its double sum.** -/
theorem term_le_box {k : ℕ} (f : PTm (k+2)) (a j A B : PTm n) (xs : Fin k → PTm n)
    (ha : Γ ⊢[PRAAx] lt a A) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] le (Syn.subst (Matrix.vecCons j (Matrix.vecCons a xs)) f) (box f A B xs) := by
  have first := term_le_uniform (Γ := Γ) f j B (Matrix.vecCons a xs) hj
  have second := term_le_uniform (Γ := Γ) (inner f) a A (Matrix.vecCons B xs) ha
  have shape : Syn.subst (Matrix.vecCons a (Matrix.vecCons B xs)) (inner f) =
      uniform f B (Matrix.vecCons a xs) := by
    simp only [inner, subst_uniform, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · rfl
    · simp only [Matrix.cons_val_succ, Syn.subst_var]
  rw [shape] at second
  exact le_trans first second

/-! ## Substitution through the vertex-dependent floors -/

theorem subst_queryStage {m : ℕ} (σ : Fin n → PTm m) (q J s a tpos tneg : PTm n) :
    Syn.subst σ (queryStage q J s a tpos tneg) =
      queryStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ s) (Syn.subst σ a)
        (Syn.subst σ tpos) (Syn.subst σ tneg) := by
  simp [queryStage, observationStage, firstStage, pairCost,
    RetainedLocalComparisonSchedule.degreeStage, RetainedLocalComparisonSchedule.scale]

theorem subst_witnessLength {m : ℕ} (σ : Fin n → PTm m) (r q J a tpos tneg : PTm n) :
    Syn.subst σ (witnessLength r q J a tpos tneg) =
      witnessLength (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ a)
        (Syn.subst σ tpos) (Syn.subst σ tneg) := by
  simp [witnessLength, referenceIndex, subst_queryStage,
    PrimeRemainderPrincipalLogDerivative.reportLength, PrincipalPrescribedCofinalComparison.cost]

theorem subst_prescribedStage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (prescribedStage q J L) =
      prescribedStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp [prescribedStage, PrincipalRightGridFormula.samplingPrecisionT,
    CountedGridResolutionTerm.resolutionT, CountedGridResolutionTerm.precisionExponentT,
    CountedGridResolutionTerm.majorantT, pw, one, two]

theorem subst_workingPrecision {m : ℕ} (σ : Fin n → PTm m) (q J s : PTm n) :
    Syn.subst σ (workingPrecision q J s) =
      workingPrecision (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ s) := by
  simp [workingPrecision, PrincipalTaylorOuterAgreement.comparisonCost,
    PrincipalTaylorOuterAgreement.prefixCost, PrincipalTaylorCommonCutoff.cutoffCost,
    PrincipalTaylorCommonClock.retimingCost]

theorem subst_shell {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (shell q J L) = shell (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp [shell, PrincipalTaylorPrescribedBudget.activeShell,
    PrincipalTaylorPrescribedBudget.suffixPrecision, subst_workingPrecision,
    subst_prescribedStage]

theorem subst_phaseFloor {m : ℕ} (σ : Fin n → PTm m) (q J L steps a b u v den : PTm n) :
    Syn.subst σ (phaseFloor q J L steps a b u v den) =
      phaseFloor (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) (Syn.subst σ steps)
        (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ den) := by
  simp [phaseFloor, subst_shell, RawCharacterPrunedSampling.inputPrecision,
    RawCharacterPrunedSampling.shortCutoff, subst_workingPrecision, subst_prescribedStage, two]

theorem subst_weightFloor {m : ℕ} (σ : Fin n → PTm m) (q J L p b : PTm n) :
    Syn.subst σ (weightFloor q J L p b) =
      weightFloor (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) (Syn.subst σ p)
        (Syn.subst σ b) := by
  simp [weightFloor, subst_shell, RawCharacterPrunedSampling.inputPrecision,
    RawCharacterPrunedSampling.shortCutoff, subst_workingPrecision, subst_prescribedStage,
    PrincipalTaylorOuterRows.samplingClock, RawCharacterRealWeightAgreement.rawClock,
    RawCharacterRealWeightAgreement.comparisonBit, two]

/-! ## The three bounds over the box of vertices

The variables of the bodies are `0 = j`, `1 = a`, `2 = q`, `3 = J`, `4 = v`, `5 = b`, `6 = H`,
`7 = D`, and `8` (the number of steps, or the precision). -/

/-- The stage floors at a vertex and at its forward vertex. -/
def stageBody : PTm 8 :=
  queryStage (var 2) (var 3) (var 4) (var 1) (var 0) (var 5*var 6)+
    queryStage (var 2) (var 3) (var 4) (var 1*var 7+var 5) (var 0*var 7) ((var 5*var 7)*var 6)

/-- The phase floors at a vertex and at its forward vertex. -/
def phaseBody : PTm 9 :=
  phaseFloor (var 2) (var 3) (witnessLength (var 4) (var 2) (var 3) (var 1) (var 0) (var 5*var 6))
      (var 8) (var 1) (var 5) (var 0) (var 5*var 6) (var 5)+
    phaseFloor (var 2) (var 3)
      (witnessLength (var 4) (var 2) (var 3) (var 1*var 7+var 5) (var 0*var 7)
        ((var 5*var 7)*var 6))
      (var 8) (var 1*var 7+var 5) (var 5*var 7) (var 0*var 7) ((var 5*var 7)*var 6)
      (var 5*var 7)

/-- The weight floors at a vertex and at its forward vertex. -/
def weightBody : PTm 9 :=
  weightFloor (var 2) (var 3)
      (witnessLength (var 4) (var 2) (var 3) (var 1) (var 0) (var 5*var 6)) (var 8) (var 5)+
    weightFloor (var 2) (var 3)
      (witnessLength (var 4) (var 2) (var 3) (var 1*var 7+var 5) (var 0*var 7)
        ((var 5*var 7)*var 6))
      (var 8) (var 5*var 7)

/-- A stage above the stage floors of all vertices `a ≤ 3·b`, `j < 2·b·H`. -/
def stageBound (q J v b H D : PTm n) : PTm n :=
  box stageBody (succ (num 3*b)) (two*(b*H)) ![q, J, v, b, H, D]

/-- A precision above the phase floors of all vertices `a ≤ 3·b`, `j < 2·b·H`. -/
def phaseBound (q J v b H D steps : PTm n) : PTm n :=
  box phaseBody (succ (num 3*b)) (two*(b*H)) ![q, J, v, b, H, D, steps]

/-- A clock above the weight floors of all vertices `a ≤ 3·b`, `j < 2·b·H`. -/
def weightBound (q J v b H D p : PTm n) : PTm n :=
  box weightBody (succ (num 3*b)) (two*(b*H)) ![q, J, v, b, H, D, p]

theorem stage_sum_le (q J v b H D a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le
      (queryStage q J v a j (b*H)+queryStage q J v (a*D+b) (j*D) ((b*D)*H))
      (stageBound q J v b H D) := by
  have h := term_le_box (Γ := Γ) stageBody a j (succ (num 3*b)) (two*(b*H)) ![q, J, v, b, H, D]
    (Order.lt_succ_of_le ha) hj
  simpa [stageBody, stageBound, subst_queryStage, Matrix.cons_val] using h

theorem phase_sum_le (q J v b H D steps a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength v q J a j (b*H)) steps a b j (b*H) b+
        phaseFloor q J (witnessLength v q J (a*D+b) (j*D) ((b*D)*H)) steps (a*D+b) (b*D) (j*D)
          ((b*D)*H) (b*D))
      (phaseBound q J v b H D steps) := by
  have h := term_le_box (Γ := Γ) phaseBody a j (succ (num 3*b)) (two*(b*H))
    ![q, J, v, b, H, D, steps] (Order.lt_succ_of_le ha) hj
  simpa [phaseBody, phaseBound, subst_phaseFloor, subst_witnessLength, Matrix.cons_val] using h

theorem weight_sum_le (q J v b H D p a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le
      (weightFloor q J (witnessLength v q J a j (b*H)) p b+
        weightFloor q J (witnessLength v q J (a*D+b) (j*D) ((b*D)*H)) p (b*D))
      (weightBound q J v b H D p) := by
  have h := term_le_box (Γ := Γ) weightBody a j (succ (num 3*b)) (two*(b*H))
    ![q, J, v, b, H, D, p] (Order.lt_succ_of_le ha) hj
  simpa [weightBody, weightBound, subst_weightFloor, subst_witnessLength, Matrix.cons_val] using h

/-- The stage floor of a vertex is at most the uniform stage. -/
theorem query_stage_le (q J v b H D a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le (queryStage q J v a j (b*H)) (stageBound q J v b H D) :=
  le_trans (le_add_right _ _) (stage_sum_le q J v b H D a j ha hj)

/-- The stage floor of the forward vertex is at most the uniform stage. -/
theorem forward_stage_le (q J v b H D a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le (queryStage q J v (a*D+b) (j*D) ((b*D)*H)) (stageBound q J v b H D) :=
  le_trans (le_add_left _ _) (stage_sum_le q J v b H D a j ha hj)

/-- The phase floor of a vertex is at most the uniform precision. -/
theorem phase_floor_le (q J v b H D steps a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le (phaseFloor q J (witnessLength v q J a j (b*H)) steps a b j (b*H) b)
      (phaseBound q J v b H D steps) :=
  le_trans (le_add_right _ _) (phase_sum_le q J v b H D steps a j ha hj)

/-- The phase floor of the forward vertex is at most the uniform precision. -/
theorem forward_phase_le (q J v b H D steps a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength v q J (a*D+b) (j*D) ((b*D)*H)) steps (a*D+b) (b*D) (j*D)
        ((b*D)*H) (b*D))
      (phaseBound q J v b H D steps) :=
  le_trans (le_add_left _ _) (phase_sum_le q J v b H D steps a j ha hj)

/-- The weight floor of a vertex is at most the uniform clock. -/
theorem weight_floor_le (q J v b H D p a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le (weightFloor q J (witnessLength v q J a j (b*H)) p b)
      (weightBound q J v b H D p) :=
  le_trans (le_add_right _ _) (weight_sum_le q J v b H D p a j ha hj)

/-- The weight floor of the forward vertex is at most the uniform clock. -/
theorem forward_weight_le (q J v b H D p a j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] lt j (two*(b*H))) :
    Γ ⊢[PRAAx] le (weightFloor q J (witnessLength v q J (a*D+b) (j*D) ((b*D)*H)) p (b*D))
      (weightBound q J v b H D p) :=
  le_trans (le_add_left _ _) (weight_sum_le q J v b H D p a j ha hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerScheduleUniform
