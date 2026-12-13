import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartRate

/-! Internalize the derivative modulus for the normalized local
sigma section. The radius precedes the refinement and the signed
step. The observation clock is chosen only afterwards. -/

set_option autoImplicit false
set_option maxHeartbeats 305000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartModulus

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode subst_decode)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianNameArithmetic (subst_multiplyData subst_multiplyModulus)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (subst_binaryLength)
open TerminalVacuumJacobiChartOverlap (gData jData tData)
open TerminalVacuumJacobiSigmaChartIdentity (ratioF ratio sectionData stepData)
open TerminalVacuumJacobiSigmaChartRate (clock radius normalized_ratio)
open TerminalVacuumJacobiSigmaNormalize (damping undo scalar sigma weight)
open TerminalVacuumJacobiSignedGeometry (size)
open TerminalVacuumJacobiChartDerivative (subst_size subst_neighborhood subst_quotientBits subst_derivativeBits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst TerminalVacuumJacobiSigmaDerivativeNameApart.height
  [TerminalVacuumJacobiSigmaDerivativeNameApart.denominatorBound,
    TerminalVacuumJacobiSigmaDerivativeNameApart.exponent,TerminalVacuumJacobiSigmaDerivativeApart.radialDenominator,
    TerminalVacuumJacobiWindowBound.cap,TerminalVacuumJacobiWindowBound.subst_rowCap,
    TerminalVacuumJacobiCofinal.head,pw]
ipra_subst TerminalVacuumJacobiSigmaChartZero.derivativeData
  [TerminalVacuumJacobiDerivativeName.subst_data,ZT.subst_ofNat]
ipra_subst TerminalVacuumJacobiSigmaChartZero.inverseData
  [GaussianNameReciprocal.subst_nameData]
ipra_subst TerminalVacuumJacobiSigmaUnitRate.cost [GaussianNameBounds.subst_U]
ipra_subst TerminalVacuumJacobiSigmaUnitRate.precision
ipra_subst TerminalVacuumJacobiSigmaUniformUnit.working
ipra_subst TerminalVacuumJacobiSigmaUniformSlope.sampleBits

namespace ClockSubst

ipra_subst TerminalVacuumJacobiSigmaUniformUnit.radius
ipra_subst TerminalVacuumJacobiSigmaUniformUnit.clock

end ClockSubst

ipra_subst radius [TerminalVacuumJacobiSigmaChartRate.precision,ClockSubst.subst_radius]
ipra_subst clock [TerminalVacuumJacobiSigmaChartRate.precision,ClockSubst.subst_clock]
ipra_subst TerminalVacuumJacobiChartTransitionInverse.radialHeight
  [TerminalVacuumJacobiChartTransitionInverse.radialDivisor,TerminalVacuumJacobiChartTransitionInverse.radialCeiling,pw]
ipra_subst damping [tData]
ipra_subst undo [TerminalVacuumJacobiChartTransitionInverse.inverseData,
  TerminalVacuumJacobiChartTransitionInverse.height,tData,GaussianNameReciprocal.subst_nameData]
ipra_subst scalar
ipra_subst TerminalVacuumJacobiSigmaName.twistedData [jData]
ipra_subst TerminalVacuumJacobiSigmaName.candidateData [TerminalVacuumJacobiHermitianSection.inverseData,
  TerminalVacuumJacobiHermitianSection.factorHeight,GaussianNameReciprocal.subst_nameData]
ipra_subst sigma
ipra_subst weight [gData]
ipra_subst sectionData
ipra_subst stepData [TerminalVacuumJacobiReciprocalStepName.subst_nameData]
ipra_subst ratio

def estimate (d H t x j : PTm n) :=
  let u := decode (fstT (sndT x))
  let v := decode (sndT (sndT x))
  distanceBounded (ap2 ratioF j (ratio (fstT x) d H u v)) qone one (unit t)

def allowed (r x : PTm n) :=
  let m := fstT x
  let w := size (decode (fstT (sndT x))) (decode (sndT (sndT x)))
  le one m ⋏ le one w ⋏ le (unit r*w) m

def tail (d H t x p : PTm n) : Fm PTm n := .all
  (le (Syn.shift p) (var 0) ⟶ estimate (Syn.shift d) (Syn.shift H) (Syn.shift t) (Syn.shift x) (var 0))

def limit (d H t x : PTm n) : Fm PTm n :=
  .ex (tail (Syn.shift d) (Syn.shift H) (Syn.shift t) (Syn.shift x) (var 0))

def ball (d H t r : PTm n) : Fm PTm n := .all
  (allowed (Syn.shift r) (var 0) ⟶ limit (Syn.shift d) (Syn.shift H) (Syn.shift t) (var 0))

def unitDerivative (d H : PTm n) : Fm PTm n :=
  .all (.ex (ball (Syn.shift (Syn.shift d)) (Syn.shift (Syn.shift H)) (var 1) (var 0)))

ipra_subst estimate [subst_decode,subst_distanceBounded]
ipra_subst allowed [subst_decode]
ipra_subst tail [Syn.subst_shift,Syn.shift_subst]
ipra_subst limit [Syn.subst_shift,Syn.shift_subst]
ipra_subst ball [Syn.subst_shift,Syn.shift_subst]

private theorem late (d H t x : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] allowed (radius d H t) x) :
    Γ ⊢[PRAAx] tail d H t x (clock (fstT x) d H t (decode (fstT (sndT x))) (decode (sndT (sndT x)))) := by
  unfold tail
  ipra_enter [hj] with [hd,hH,h] using [subst_clock,subst_decode,subst_estimate,subst_allowed,subst_radius]
  ipra_scope j sh Δ shifting [d,H,t,x]
  exact normalized_ratio (fstT x') d' H' t' j _ _ h.andE₁ hd hH h.andE₂.andE₁ h.andE₂.andE₂ hj

private theorem lim_intro (d H t x p : PTm n) (h : Γ ⊢[PRAAx] tail d H t x p) :
    Γ ⊢[PRAAx] limit d H t x := by
  unfold limit
  refine .exI p ?_
  simpa only [subst_tail,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h

private theorem at_radius (d H t : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] ball d H t (radius d H t) := by
  unfold ball
  ipra_enter [h] with [hd,hH] using [subst_radius,subst_allowed,subst_limit]
  ipra_scope x sh Δ
  exact lim_intro _ _ _ _ _ (late (sh d) (sh H) (sh t) x hd hH h)

private theorem inst_subst_shift (p x : PTm n) :
    Syn.subst (Syn.inst x) (Syn.subst (fun i => var i.succ) p) = p := by
  change Syn.subst (Syn.inst x) (Syn.shift p) = p
  simp only [Syn.subst_inst_shift]

private theorem inst_one (x : PTm (n+1)) :
    Syn.inst x (1 : Fin (n+2)) = var 0 := rfl

theorem derivative_one (d H : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] unitDerivative d H := by
  unfold unitDerivative
  ipra_enter with [hd,hH] using [subst_ball]
  ipra_scope t sh Δ
  have paid := at_radius (sh d) (sh H) t hd hH
  refine .exI (radius (sh d) (sh H) t) ?_
  simpa only [subst_ball,Syn.subst_var,Syn.inst_zero,inst_one,Syn.subst_inst_shift,inst_subst_shift,sh,t,Syn.shift] using paid

#print axioms derivative_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartModulus
