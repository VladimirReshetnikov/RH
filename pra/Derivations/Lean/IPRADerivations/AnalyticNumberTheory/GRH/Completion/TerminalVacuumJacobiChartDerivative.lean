import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNamedDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiInteriorNeighborhood

/-! A native chart-level differentiability certificate. For each
requested precision it supplies a positive dyadic physical radius.
Every nonzero signed chart step in that radius has a named quotient
whose entire late tail approaches the named derivative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode subst_decode)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (subst_binaryLength)
open TerminalVacuumJacobiDisplacementName (subst_realCoordinate)
open TerminalVacuumJacobiGaugeDecay (subst_rowCap)
open TerminalVacuumJacobiInteriorNeighborhood (radiusBits)
open TerminalVacuumJacobiNamedDerivative (quotientBits derivativeBits quotient_at)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def zshift (a : ZT n) : ZT (n+1) := ⟨Syn.shift a.pos,Syn.shift a.neg⟩

private theorem subst_zshift {m : ℕ} (a : ZT n) (σ : Fin n → PTm m) :
    (zshift a).subst (Syn.up σ) = zshift (a.subst σ) := by
  simp only [zshift,ZT.subst,Syn.subst_shift,Syn.shift_subst,Syn.up_succ]

private theorem inst_zshift (a : ZT n) (x : PTm n) :
    (zshift a).subst (Syn.inst x) = a := by
  cases a
  simp only [zshift,ZT.subst,Syn.subst_inst_shift]

private theorem inst_subst_shift (p x : PTm n) :
    Syn.subst (Syn.inst x) (Syn.subst (fun i => var i.succ) p) = p := by
  change Syn.subst (Syn.inst x) (Syn.shift p) = p
  simp only [Syn.subst_inst_shift]

private theorem inst_one (x : PTm (n+1)) :
    Syn.inst x (1 : Fin (n+2)) = var 0 := rfl

ipra_subst size [subst_zabs,subst_realCoordinate]
ipra_subst TerminalVacuumJacobiSmallStep.inverseIndex [quo]
ipra_subst TerminalVacuumJacobiSmallStep.reserve
ipra_subst TerminalVacuumJacobiExternalStepQuotient.valueCap
  [TerminalVacuumJacobiOriginApartUniform.cap,TerminalVacuumJacobiGaugeBound.cap,pw]
ipra_subst TerminalVacuumJacobiExternalStepQuotient.clock
ipra_subst TerminalVacuumJacobiLocalStepBudget.accuracy
ipra_subst TerminalVacuumJacobiGaugeNameQuotient.valueAccuracy
ipra_subst quotientBits
ipra_subst derivativeBits

ipra_subst TerminalVacuumJacobiSmallStep.valueCharge
  [TerminalVacuumJacobiNormalizedGaugeCofinal.cost,TerminalVacuumJacobiNormalizedGaugeCofinal.inverseCap,
    TerminalVacuumJacobiOriginApartUniform.cap,TerminalVacuumJacobiGaugeBound.cap,pw]
ipra_subst TerminalVacuumJacobiSmallStep.cutoffConstant
  [TerminalVacuumJacobiDerivativeCofinal.head,TerminalVacuumJacobiJointQuotientSchedule.derivativeBudget,
    TerminalVacuumJacobiNormalizedDerivativeCofinal.cost,TerminalVacuumJacobiNormalizedDerivativeCofinal.inverseCap,
    TerminalVacuumJacobiOriginApartUniform.cap,TerminalVacuumJacobiDerivativeBound.cap,
    TerminalVacuumJacobiDerivativeBound.subst_rowCap,TerminalVacuumJacobiDerivativeTail.subst_derivativeCap,pw]
ipra_subst TerminalVacuumJacobiSmallStep.threshold [TerminalVacuumJacobiVerticalIncrement.extent]
ipra_subst TerminalVacuumJacobiLocalStepBudget.remainderCost
  [TerminalVacuumJacobiOriginApartUniform.cap,TerminalVacuumJacobiAcrossWindow.errorCap,
    TerminalVacuumJacobiVerticalWindow.pairError,TerminalVacuumJacobiCentreShiftBound.cap,
    TerminalVacuumJacobiVerticalRate.errorCap,TerminalVacuumJacobiVerticalIncrement.extent,
    TerminalVacuumJacobiHorizontalRate.uniformMoment,TerminalVacuumJacobiHorizontalRate.initialMoment,
    TerminalVacuumJacobiHorizontalRate.sampleCap,TerminalVacuumJacobiFrequencyDecay.momentCap,pw]
ipra_subst TerminalVacuumJacobiLocalStepBudget.neighborhood
ipra_subst TerminalVacuumJacobiInteriorNeighborhood.boundaryBits [subst_zabs,quo]
ipra_subst radiusBits

namespace QuotientSubst

ipra_subst TerminalVacuumJacobiQuotientName.differenceData
  [TerminalVacuumJacobiGaugeValueName.subst_data,GaussianNameArithmetic.subst_addData,
    GaussianNameRingLaws.subst_negativeData,ZT.subst_add]
ipra_subst TerminalVacuumJacobiQuotientName.nameData
  [GaussianNameArithmetic.subst_multiplyData,TerminalVacuumJacobiReciprocalStepName.subst_nameData]

end QuotientSubst

def estimate (N d H B t k l : PTm n) (a b u v : ZT n) : Fm PTm n :=
  distanceBounded (ap2 TerminalVacuumJacobiQuotientName.nameF k (TerminalVacuumJacobiQuotientName.nameData N d H a b u v))
    (ap2 TerminalVacuumJacobiDerivativeName.nameF l (TerminalVacuumJacobiDerivativeName.data N d H B a b))
    one (unit t)

ipra_subst estimate [QuotientSubst.subst_nameData,TerminalVacuumJacobiDerivativeName.subst_data]

def tail (N d H B t p : PTm n) (a b u v : ZT n) : Fm PTm n :=
  let sh := Syn.shift
  let w := zshift (n := n)
  .all ((le (sh p) (fstT (var 0)) ⋏ le (sh p) (sndT (var 0))) ⟶
    estimate (sh N) (sh d) (sh H) (sh B) (sh t) (fstT (var 0)) (sndT (var 0)) (w a) (w b) (w u) (w v))

ipra_subst tail [Syn.subst_shift,Syn.shift_subst,subst_zshift]

def stepAt (N d H B t : PTm n) (a b u v : ZT n) : Fm PTm n :=
  let sh := Syn.shift
  let w := zshift (n := n)
  .ex (tail (sh N) (sh d) (sh H) (sh B) (sh t) (var 0) (w a) (w b) (w u) (w v))

ipra_subst stepAt [Syn.subst_shift,Syn.shift_subst,subst_zshift]

def radiusRule (N d H B t r : PTm n) (a b : ZT n) : Fm PTm n :=
  let sh := Syn.shift
  let w := zshift (n := n)
  let u := decode (fstT (var 0))
  let v := decode (sndT (var 0))
  .all ((le one (size u v) ⋏ le (unit (sh r)*size u v) (sh N)) ⟶
    stepAt (sh N) (sh d) (sh H) (sh B) (sh t) (w a) (w b) u v)

ipra_subst radiusRule [Syn.subst_shift,Syn.shift_subst,subst_zshift,subst_decode]

def chartDerivativeAt (N d H B : PTm n) (a b : ZT n) : Fm PTm n :=
  let sh := fun (p : PTm n) => Syn.shift (Syn.shift p)
  let w := fun (z : ZT n) => zshift (zshift z)
  .all (.ex (radiusRule (sh N) (sh d) (sh H) (sh B) (var 1) (var 0) (w a) (w b)))

def precisionFloor (N d t : PTm n) (u v : ZT n) :=
  quotientBits N d t u v+derivativeBits t

ipra_subst precisionFloor

private theorem tail_paid (N d H B t : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (TerminalVacuumJacobiLocalStepBudget.neighborhood d B t)*size u v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) :
    Γ ⊢[PRAAx] tail N d H B t (precisionFloor N d t u v) a b u v := by
  unfold tail
  ipra_enter [after] with [hN,hd,step,small,early,late,band] using [subst_precisionFloor,subst_estimate,subst_size,subst_neighborhood]
  ipra_scope p sh Δ
  let w := zshift (n := n)
  have hq : Δ ⊢[PRAAx] le (quotientBits (sh N) (sh d) (sh t) (w u) (w v)) (fstT p) :=
    le_trans (le_add_right _ _) after.andE₁
  have hl : Δ ⊢[PRAAx] le (derivativeBits (sh t)) (sndT p) :=
    le_trans (le_add_left _ _) after.andE₂
  change Δ ⊢[PRAAx] estimate (sh N) (sh d) (sh H) (sh B) (sh t) (fstT p) (sndT p)
    (w a) (w b) (w u) (w v)
  exact quotient_at (sh N) (sh d) (sh H) (sh B) (sh t) (fstT p) (sndT p) (w a) (w b) (w u) (w v)
    hN hd step small early late band hq hl

private theorem at_radius (N d H B t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (inside : Γ ⊢[PRAAx] lt (zabs b) H) (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) :
    Γ ⊢[PRAAx] radiusRule N d H B t (radiusBits N d H B t b) a b := by
  unfold radiusRule
  ipra_enter [allowed] with [hN,hd,inside,band] using [subst_stepAt,subst_decode,subst_size,subst_radiusBits]
  ipra_scope p sh Δ
  let w := zshift (n := n)
  let u := decode (fstT p)
  let v := decode (sndT p)
  change Δ ⊢[PRAAx] stepAt (sh N) (sh d) (sh H) (sh B) (sh t) (w a) (w b) u v
  have budget := TerminalVacuumJacobiInteriorNeighborhood.paid (sh N) (sh d) (sh H) (sh B) (sh t) (w b) u v
    inside allowed.andE₂
  have tail := tail_paid (sh N) (sh d) (sh H) (sh B) (sh t) (w a) (w b) u v hN hd
    allowed.andE₁ budget.andE₁ (le_of_lt inside) budget.andE₂ band
  unfold stepAt
  refine .exI (precisionFloor (sh N) (sh d) (sh t) u v) ?_
  simpa only [subst_tail,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,inst_zshift] using tail

/-- The point name and its derivative are regular, and the derivative
modulus holds internally over every sufficiently small nonzero signed
chart step and all sufficiently late quotient and derivative samples. -/
theorem chart_differentiable_at (N d H B : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (inside : Γ ⊢[PRAAx] lt (zabs b) H) (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) :
    Γ ⊢[PRAAx] pointCN TerminalVacuumJacobiGaugeValueName.nameF (TerminalVacuumJacobiGaugeValueName.data N d H a b) ⋏
      pointCN TerminalVacuumJacobiDerivativeName.nameF (TerminalVacuumJacobiDerivativeName.data N d H B a b) ⋏
      chartDerivativeAt N d H B a b := by
  refine .andI (TerminalVacuumJacobiGaugeValueName.point_name N d H a b hN hd) (.andI
    (TerminalVacuumJacobiDerivativeName.point_name N d H B a b hN hd band) ?_)
  unfold chartDerivativeAt
  ipra_enter with [hN,hd,inside,band] using [subst_radiusRule]
  ipra_scope t sh Δ
  let w := zshift (n := n)
  have paid := at_radius (sh N) (sh d) (sh H) (sh B) t (w a) (w b) hN hd inside band
  refine .exI (radiusBits (sh N) (sh d) (sh H) (sh B) t (w b)) ?_
  simpa only [subst_radiusRule,Syn.subst_var,Syn.inst_zero,inst_one,Syn.subst_inst_shift,inst_subst_shift,inst_zshift,sh,t,w,Syn.shift] using paid

#print axioms chart_differentiable_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartDerivative
