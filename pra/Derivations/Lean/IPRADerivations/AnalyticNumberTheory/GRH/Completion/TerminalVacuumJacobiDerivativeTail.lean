import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFrequencyDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGeometricWindow
import IPRADerivations.Core.LogicTactics

/-! Absolute tail control for the actual signed first-moment Fourier
rows, with a clock that pays Gaussian decay at the entire cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExponentialReference (unit_monotone)
open GaussianFourierPhasePoint (point_bound)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open MetricTactics (bounded_sum_same)
open QSumTactics (qsum_split_of_eq)
open TerminalVacuumJacobiDerivativeRows
open TerminalVacuumJacobiFrequencyDecay (frequency frequency_upper)
open TerminalVacuumJacobiGaugeDecay (sample_decay)
open TerminalVacuumJacobiGeometricWindow (cappedDecay sum_capped)
open TerminalVacuumJacobiHorizontalSlope (slope)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiNativeSlope (signedSlope sign_cases slope_read)
open TerminalVacuumJacobiSummand (halfIndex)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "C" => pw (num 3) (num 8)

def derivativeCap (B : PTm n) := num 24*(succ B)*C

ipra_subst derivativeCap [pw]

/-- The stored slope has magnitude at most four times its integer frequency. -/
theorem slope_bound (h : PTm n) (f : ZT n) :
    Γ ⊢[PRAAx] bounded (signedSlope h f) (num 4*zabs f) one := by
  have hr := (pi_guard (Γ := Γ) h).andE₁
  have hg := pi_sample_upper (Γ := Γ) h
  have fit : Γ ⊢[PRAAx] le (one*(zabs f*piNumerator h)) ((num 4*zabs f)*piDenominator h) := by
    ipra_le 𝔞(zabs f)*sl hg
  refine .orE (sign_cases f) ?_ ?_
  · exact bound_congr (slope_read false h (zabs f) f Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (point_bound false _ _ _ _ hr.wk (le_refl one) fit.wk)
  · exact bound_congr (slope_read true h (zabs f) f Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (point_bound true _ _ _ _ hr.wk (le_refl one) fit.wk)

private theorem frequency_dyadic (back : Bool) (N B j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] le (frequency back N j b) (two*succ B*unit (num 3*j)) := by
  have above := frequency_upper back N B j b hN band
  have grow : Γ ⊢[PRAAx] le (two*(j+num 3+B)) (two*succ B*(j+num 3)) := by ipra_le!
  have dj : Γ ⊢[PRAAx] le (j+num 3) (two*succ j) := by ipra_le sl hj
  have u : Γ ⊢[PRAAx] le (two*succ j) (unit (succ j)) :=
    le_congr (.eqRefl _) ((pw_succ two j).eqTrans (mul_comm _ _)).eqSymm
      (mul_le_mul_left two (RationalClosure.succ_le_two_pow j))
  have j' : Γ ⊢[PRAAx] le (succ j) (num 3*j) := by ipra_le 2*sl hj+1
  exact le_trans (le_trans above grow) (mul_le_mul_left _
    (le_trans (le_trans dj u) (unit_monotone j')))

/-- The actual derivative summand has a dyadic envelope for either sign. -/
theorem sample_decay_at (back : Bool) (p q N c e H h B j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hj : Γ ⊢[PRAAx] le (num 8) j) (hour : Γ ⊢[PRAAx] le (num 6*j) q) :
    Γ ⊢[PRAAx] bounded (derivativeSample p q N c e H h a b (mode back N b j))
      (derivativeCap B) (unit (num 3*j)) := by
  let R := num 3*j
  let f := halfIndex (mode back N b j)
  have abs := sample_decay back p q N c e H j a b hN he hc hj hour
  have prod := bounded_product_one_right (unit_positive (num 6*j)) abs (slope_bound h f)
  have dbl : Γ ⊢[PRAAx] unit (num 6*j) ≐ unit R*unit R :=
    (congrAp2 powF (by unfold R; ipra_ring : Γ ⊢[PRAAx] num 6*j ≐ R+R) (.eqRefl two)).eqTrans (pw_add two R R)
  have fit := frequency_dyadic back N B j b hN band (le_trans (by ipra_le!) hj)
  change Γ ⊢[PRAAx] le (zabs f) (two*succ B*unit R) at fit
  have pay : Γ ⊢[PRAAx] le (((num 3*C)*(num 4*zabs f))*unit R) (derivativeCap B*unit (num 6*j)) := by
    refine le_congr (.eqRefl _) (congrMul (.eqRefl _) dbl.eqSymm) ?_
    unfold derivativeCap
    ipra_le 12*𝔞(C)*𝔞(unit R)*sl fit
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive R) pay prod

/-- Extending the derivative cutoff adds an explicitly summable dyadic tail. -/
theorem cutoff_tail (p q N c e H h B K L : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hK : Γ ⊢[PRAAx] le (num 8) K) (hour : Γ ⊢[PRAAx] le (num 6*(K+L)) q) :
    Γ ⊢[PRAAx] distanceBounded (derivativeWindow p q N c e H h (K+L) a b)
      (derivativeWindow p q N c e H h K a b) (num 8*(two*derivativeCap B)) (num 7*unit (num 3*K)) := by
  let x := derivativeData p q N c e H h a b
  let A := two*derivativeCap B
  let D := unit (num 3*K)
  have hA : Γ ⊢[PRAAx] le one A := by
    unfold A derivativeCap
    exact Common.one_le_mul _ _ (by ipra_le!) (Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!)
      (Common.one_le_succ B)) (GaussianFactorBudget.power_positive _ _ (by ipra_le!)))
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      cappedDecay (offB derivativeBody) (var 0) (Syn.shift (pairT K x)) (Syn.shift A) (Syn.shift D)) := by
    unfold cappedDecay
    ipra_enter [hi] with [hN,he,hc,band,hK,hour] using [x,A,D,unit,pw,subst_derivativeData,subst_derivativeCap]
    ipra_scope i sh Δ
    let j := sh K+i
    let w := fun (r : ZT n) => r.subst (fun l => var l.succ)
    let x' := derivativeData (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh h) (w a) (w b)
    have guard := le_trans hK (le_add_right (sh K) i)
    have late : Δ ⊢[PRAAx] le (num 6*j) (sh q) :=
      le_trans (mul_le_mul_left _ (add_le_add_left _ (le_of_lt hi))) hour
    have reads := (inst2_offB_pair (Γ := Δ) derivativeBody i (sh K) x').eqTrans
      (derivative_body_at (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh h) j (w a) (w b))
    have source (back : Bool) := sample_decay_at back (sh p) (sh q) (sh N) (sh c) (sh e) (sh H)
      (sh h) (sh B) j (w a) (w b) hN he hc band guard late
    have rows := bounded_sum_same (unit_positive (num 3*j)) (source false) (source true)
    have power : Δ ⊢[PRAAx] unit (num 3*j) ≐ unit (num 3*sh K)*pw (num 8) i := by
      unfold j
      exact (congrAp2 powF (by ipra_ring : Δ ⊢[PRAAx] num 3*(sh K+i) ≐ num 3*sh K+num 3*i) (.eqRefl two)).eqTrans
        ((pw_add two _ _).eqTrans (congrMul (.eqRefl _) (by ipra_pow_eq)))
    change Δ ⊢[PRAAx] bounded (inst2 (offB derivativeBody) i (pairT (sh K) x')) (two*derivativeCap (sh B)) (unit (num 3*sh K)*pw (num 8) i)
    exact bound_congr reads.eqSymm (by ipra_ring) power rows
  have tail := sum_capped (offB derivativeBody) L (pairT K x) A D hA (unit_positive _) rows
  have split := qsum_split_of_eq derivativeBody (Γ := Γ) (x := x) (.eqRefl (K+L))
  have suffix := sum_canonical (Γ := Γ) (offB derivativeBody) L (pairT K x)
  have read := (qsub_congr split (.eqRefl _)).eqTrans
    (qadd_sub_cancel (sum derivativeBody K x) (sum (offB derivativeBody) L (pairT K x)) suffix)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) tail

#print axioms slope_bound
#print axioms sample_decay_at
#print axioms cutoff_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeTail
