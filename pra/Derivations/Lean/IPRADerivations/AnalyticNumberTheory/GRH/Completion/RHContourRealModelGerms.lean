import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelReference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapCoefficients

/-! The regularized root model supplies the chart inputs of the real
continuation. Its coefficient lists remain canonical when the path crosses one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelGerms

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ActualScheduleClock (degreeProgram)
open ChartDictionaryGerms (sum_canonical)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open AgreementChainModel (onStage on_stage)
open WideTransformCharts (onDatum on_datum)
open PoleSumChart (polarApart polarRadius polarCap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RHContourRealModelReference (anchor)
open WideCapAssembly (wideGermInputs)
open WideCapCoefficients (disk_cap_mono)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart zero_free_chart_length
  zero_free_radius_cap zero_free_overlap subst_zeroFreeChart)
open ZeroFreeModelWeights (reducedList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def program (K rb f r0 Ru Rt μ : PTm 1) (ctr : PTm 2) : PTm 3 :=
  zeroFreeChart (onDatum K) (onDatum rb) (onDatum (anchor f r0 Ru Rt)) (onDatum r0)
    (onDatum Ru) (onDatum (reducedList (qnegative (reciprocal f)) r0 Ru))
    (onDatum Rt) (onDatum (reducedList (reciprocal f) r0 Rt)) (onStage ctr) (onDatum μ) degreeProgram

theorem program_at (K rb f r0 Ru Rt μ : PTm 1) (ctr : PTm 2) (t p x : PTm n) :
    let r := inst1 r0 x
    let U := inst1 Ru x
    let T := inst1 Rt x
    let g := reciprocal (inst1 f x)
    inst3 (program K rb f r0 Ru Rt μ ctr) t p x =
      zeroFreeChart (inst1 K x) (inst1 rb x) (anchor (inst1 f x) r U T) r
        U (reducedList (qnegative g) r U) T (reducedList g r T) (inst2 ctr t x)
        (inst1 μ x) (inst3 degreeProgram t p x) := by
  simp only [program, inst3, subst_zeroFreeChart]
  simp only [← inst3.eq_1, on_datum, on_stage]
  simp only [inst1, RHContourRealModelReference.subst_anchor, ZeroFreeModelWeights.subst_reducedList,
    GaussianRationalMetric.subst_qnegative, GaussianRationalReciprocal.subst_reciprocal]

theorem canonical_at (K rb κ r0 Ru Wu Rt Wt c μ d : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) d (succ d) :=
  sum_canonical _ _ _ _

/-- A common clearance denominator covers the model poles, including
zero and the barrier point. This cap is uniform in the truncation degree. -/
theorem cap_at (K rb κ r0 Ru Wu Rt Wt c μ d F M U V A0 AR A ρ : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c one F)
    (bounds : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) V)
    (hA0 : Γ ⊢[PRAAx] le (num 3*F) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap Ru Rt F M) AR)
    (hA : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F))+two*(A0*AR)) A)
    (hρ : Γ ⊢[PRAAx] le ρ (num 64)) :
    Γ ⊢[PRAAx] diskCap (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) ρ one A one := by
  have reach' : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (one*(V*one)) := by ipra_le! with [reach]
  have A0' : Γ ⊢[PRAAx] le (one*(num 3*F)) A0 := by ipra_le! with [hA0]
  exact disk_cap_mono _ _ _ _ hρ
    (zero_free_radius_cap _ _ _ _ _ _ _ _ _ _ _ one F one F M U V A0 AR A
      (le_refl _) hF (le_refl _) hF hV far far.andE₂.andE₂.andE₂ bounds hμ reach' reach' A0' hAR hA)

/-- Compare two charts of the same regularized model at successive centers.
The overlap precision can include a reserve for a later additive correction. -/
theorem overlap (K rb κ r0 Ru Wu Rt Wt c c' μ d d' F M U V J A0 AR kb e : PTm n) :
    let P := polarRadius Ru Rt F M
    let q := unit (succ (succ (succ e)+kb))
    (Γ ⊢[PRAAx] le one F) →
    (Γ ⊢[PRAAx] le one V) →
    (Γ ⊢[PRAAx] le one M) →
    (Γ ⊢[PRAAx] le two J) →
    (Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c one F) →
    (Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c' one F) →
    (Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) →
    (Γ ⊢[PRAAx] bounded μ U V) →
    (Γ ⊢[PRAAx] qadd c (qmul μ LogDerivGermOverlap.half) ≐ c') →
    (Γ ⊢[PRAAx] le (U*num 128*(two*F)) V) →
    (Γ ⊢[PRAAx] le (U*(J*F)) (V*num 8)) →
    (Γ ⊢[PRAAx] le (num 3*F) A0) →
    (Γ ⊢[PRAAx] le (polarCap Ru Rt F M) AR) →
    (Γ ⊢[PRAAx] le (two*(A0+AR)) (unit kb)) →
    (Γ ⊢[PRAAx] le (P*q) (unit (succ d)) ⋏ le (P*q) (pw J (succ d'))) →
    (Γ ⊢[PRAAx] le (monus (d'+d') d'*(A0*AR)*unit (succ (succ (succ e))))
      (pw (num 128) (succ d'))) →
    (Γ ⊢[PRAAx] le (monus (d+d) d*(A0*AR)*unit (succ (succ (succ e))))
      (unit (succ d))) →
    (Γ ⊢[PRAAx] chartOverlap (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c' μ d')
      (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) e) := by
  intro P q hF hV hM hJ far far' bounds hμ hstep reach reachJ hA0 hAR hkb precision tail' tail
  have reach' : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (one*(V*one)) := by ipra_le! with [reach]
  have reachJ' : Γ ⊢[PRAAx] le (U*(J*F)) (one*(V*num 8)) := by ipra_le! with [reachJ]
  have A0' : Γ ⊢[PRAAx] le (one*(num 3*F)) A0 := by ipra_le! with [hA0]
  have cost : Γ ⊢[PRAAx] le (M*(two*F)) P := le_add_left _ _
  have old := precision.andE₁
  have new := precision.andE₂
  have oldZero := le_trans (mul_le_mul_right q cost) old
  have newZero := le_trans (mul_le_mul_right q cost) new
  exact zero_free_overlap K rb κ r0 Ru Wu Rt Wt c c' μ d d' one F one F M U V J A0 AR kb e
    (le_refl _) hF (le_refl _) hF hJ hV hM far far'
    far.andE₂.andE₂.andE₂ far'.andE₂.andE₂.andE₂ bounds hstep hμ reach' reach' reachJ' reachJ' A0'
    hAR hkb (le_congr (.eqRefl _) (one_mul _).eqSymm old)
    (le_congr (.eqRefl _) (one_mul _).eqSymm new)
    (le_congr (.eqRefl _) (one_mul _).eqSymm oldZero)
    (le_congr (.eqRefl _) (one_mul _).eqSymm newZero)
    (by ipra_le! with [tail']) (by ipra_le! with [tail])

/-- The two successive charts supply the full one-step germ input of
the native continuation. The precision and tail inequalities fund
the transition at the demand of the next stage. -/
theorem step (K rb f r0 Ru Rt μ : PTm 1) (ctr cap : PTm 2) (D : PR 3)
    (F M U V J A0 AR kb t k x : PTm n) :
    let r := inst1 r0 x
    let R := inst1 Ru x
    let S := inst1 Rt x
    let g := reciprocal (inst1 f x)
    let c := inst2 ctr t x
    let c' := inst2 ctr (succ t) x
    let d := inst3 degreeProgram t (ap3 D t k x) x
    let d' := inst3 degreeProgram (succ t) k x
    let e := k+two
    let P := polarRadius R S F M
    let q := unit (succ (succ (succ e)+kb))
    (Γ ⊢[PRAAx] le one F) →
    (Γ ⊢[PRAAx] le one V) →
    (Γ ⊢[PRAAx] le one M) →
    (Γ ⊢[PRAAx] le two J) →
    (Γ ⊢[PRAAx] polarApart (inst1 rb x) r R S c one F) →
    (Γ ⊢[PRAAx] polarApart (inst1 rb x) r R S c' one F) →
    (Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (anchor (inst1 f x) r R S) R
      (reducedList (qnegative g) r R) S (reducedList g r S) M) →
    (Γ ⊢[PRAAx] bounded (inst1 μ x) U V) →
    (Γ ⊢[PRAAx] qadd c (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐ c') →
    (Γ ⊢[PRAAx] le (U*num 128*(two*F)) V) →
    (Γ ⊢[PRAAx] le (U*(J*F)) (V*num 8)) →
    (Γ ⊢[PRAAx] le (num 3*F) A0) →
    (Γ ⊢[PRAAx] le (polarCap R S F M) AR) →
    (Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F))+two*(A0*AR)) (inst2 cap t x)) →
    (Γ ⊢[PRAAx] le (two*(A0+AR)) (unit kb)) →
    (Γ ⊢[PRAAx] le (P*q) (unit (succ d)) ⋏ le (P*q) (pw J (succ d'))) →
    (Γ ⊢[PRAAx] le (monus (d'+d') d'*(A0*AR)*unit (succ (succ (succ e))))
      (pw (num 128) (succ d'))) →
    (Γ ⊢[PRAAx] le (monus (d+d) d*(A0*AR)*unit (succ (succ (succ e))))
      (unit (succ d))) →
    (Γ ⊢[PRAAx] wideGermInputs (program K rb f r0 Ru Rt μ ctr) cap D t k x) := by
  intro r R S g c c' d d' e P q hF hV hM hJ far far' bounds hμ hstep reach reachJ hA0 hAR hcap
    hkb precision tail' tail
  unfold wideGermInputs
  simp only [program_at]
  refine .andI (zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (.andI (canonical_at _ _ _ _ _ _ _ _ _ _ _)
    (.andI (cap_at _ _ _ _ _ _ _ _ _ _ _ F M U V A0 AR _ _ hF hV far bounds hμ reach hA0 hAR hcap
      (by ipra_le 32))
    (.andI (zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _) ?_)))
  exact overlap (inst1 K x) (inst1 rb x) (anchor (inst1 f x) r R S) r R
    (reducedList (qnegative g) r R) S (reducedList g r S) c c' (inst1 μ x) d d' F M U V J A0 AR kb e
    hF hV hM hJ far far' bounds hμ hstep reach reachJ hA0 hAR hkb precision tail' tail

#print axioms canonical_at
#print axioms cap_at
#print axioms overlap
#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelGerms
