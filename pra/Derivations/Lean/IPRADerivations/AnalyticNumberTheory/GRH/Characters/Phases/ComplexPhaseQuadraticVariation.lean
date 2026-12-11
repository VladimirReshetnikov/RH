import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseVariation
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialLinearRemainder
import IPRADerivations.Analysis.Exponential.Names.LocalEstimates.GaussianNamedExponentialLinearRate
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! # The finite phase variation with its linear and quadratic allowances -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseQuadraticVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexPhase (sample source data)
open ComplexPhaseVariation
  (exponentDifferenceF exponentDifferenceData phase_product_of_difference prefactor_samples
    baseIntervalNumerator base_interval_exponent_envelope)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem last_index_positive (p : PTm n) : Γ ⊢[PRAAx] le one (GaussianUnitDiskExponentialName.index p) := by
  let s := GaussianUnitDiskExponentialName.shifted p
  have floor : Γ ⊢[PRAAx] le two (GaussianRationalExponentialTail.cutoff one s) := by
    ipra_le! using [s, GaussianUnitDiskExponentialName.shifted, GaussianRationalExponentialTail.cutoff,
      ExponentialTail.Nt]
  ipra_le! with [GaussianRationalExponentialTail.last_successor (Γ := Γ) one s, floor]
    using [GaussianUnitDiskExponentialName.index, s]

private theorem correction_at (f : PR 2) (p x A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hAB : Γ ⊢[PRAAx] le A B)
    (bound : Γ ⊢[PRAAx] bounded (GaussianUnitDiskExponentialName.query f p x) A B)
    (can : Γ ⊢[PRAAx] canonical (GaussianUnitDiskExponentialName.query f p x)) :
    Γ ⊢[PRAAx] distanceBounded (GaussianUnitDiskExponentialName.sample f p x) qone (A*(B+A)) (B*B) := by
  let q := GaussianUnitDiskExponentialName.query f p x
  let K := GaussianUnitDiskExponentialName.index p
  have remainder := GaussianExponentialLinearRemainder.original_finite_linear_remainder
    q A B K hB hAB bound can (last_index_positive p)
  have linear : Γ ⊢[PRAAx] distanceBounded (qadd qone q) qone A B :=
    GaussianRationalReciprocal.bound_congr (qadd_sub_cancel qone q can).eqSymm (.eqRefl _) (.eqRefl _) bound
  ipra_metric_chain [GaussianUnitDiskExponentialName.sample_at f p x, remainder, linear] with [hB]

private theorem correction_samples (f : PR 2) (x A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hAB : Γ ⊢[PRAAx] le A B)
    (samples : Γ ⊢[PRAAx] GaussianNamedExponentialLinearRate.smallSamples f x A B) :
    Γ ⊢[PRAAx] GaussianNamedSmallPerturbationTransport.correctionSamples
      (GaussianUnitDiskExponentialName.nameF f) x (A*(B+A)) (num 3*(B*B)) := by
  ipra_enter with [hs := samples, ab := hAB]
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := Γ.map Fm.shift
  have b : Δ ⊢[PRAAx] le one (s B) := Order.shift_one_le hB
  have input := GaussianNamedExponentialLinearRate.sample_input f (s x) (s A) (s B)
    (GaussianUnitDiskExponentialName.shifted j) hs
  have direct := correction_at f j (s x) (s A) (s B) b ab input.andE₁ input.andE₂
  simpa only [s,j,Δ,Syn.shift,GaussianUnitDiskExponentialName.sample,PTm.subst_mul,PTm.subst_add,
    PTm.subst_num, PTm.subst_succ, PTm.subst_zero] using
    (by ipra_radius_mono direct with [b] :
      Δ ⊢[PRAAx] distanceBounded (GaussianUnitDiskExponentialName.sample f j (s x)) qone
        (num 3*(s A*(s B+s A))) (num 3*(s B*s B)))

/-- The actual phase samples admit a leading linear term and a
quadratic remainder at every precision on a contracting exponent interval. -/
theorem sample_of_difference_envelope (p q N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] source M sden) (hB : Γ ⊢[PRAAx] le one B)
    (hAB : Γ ⊢[PRAAx] le A B)
    (he : Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C) :
    Γ ⊢[PRAAx] distanceBounded (sample p N tpos tneg den) (sample q M spos sneg sden)
      (A*(B+A)*unit p*unit q+(B*B)*(unit p+unit q)) ((B*B)*unit p*unit q) := by
  let H := ComplexPhase.nameF
  let F := GaussianExactDiskShrinking.nameF exponentDifferenceF
  let E := GaussianUnitDiskExponentialName.nameF F
  let d := exponentDifferenceData N tpos tneg den M spos sneg sden
  let u := GaussianExactDiskShrinking.data d A B C
  let A' := A*(B+A)
  let D := B*B
  let B' := num 3*D
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos [hB]
  have hB' : Γ ⊢[PRAAx] le one B' := by ipra_pos [hD]
  have samples : Γ ⊢[PRAAx] GaussianNamedExponentialLinearRate.smallSamples F u A B := by
    refine .allI ?_
    let s (z : PTm n) := Syn.shift z
    have b : Γ.map Fm.shift ⊢[PRAAx] le one (s B) := Order.shift_one_le hB
    have e : Γ.map Fm.shift ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF (s d) (s A) (s B) (s C) := by
      simpa [d,s,Fm.shift,Syn.shift] using he.shift
    simpa only [F,u,s,Syn.shift,GaussianExactDiskShrinking.subst_data,GaussianExactDiskShrinking.sample] using
      Prf.andI (GaussianExactDiskShrinking.sample_bound exponentDifferenceF (var 0) (s d) (s A) (s B) (s C) b e)
        (GaussianExactDiskShrinking.sample_canonical exponentDifferenceF (var 0) (s d) (s A) (s B) (s C))
  have crossed := phase_product_of_difference N tpos tneg den M spos sneg sden A B C hN hM hB hAB he
  have raw := GaussianNamedUnitPrefactorTransport.independent_error H E H (data M spos sneg sden)
    u (data N tpos tneg den) A' B' p q hB'
    (ComplexPhase.name_regular M spos sneg sden hM.andE₁) (prefactor_samples M spos sneg sden hM)
    (correction_samples F u A B hB hAB samples) crossed
  ipra_radius_mono raw with [hB, unit_positive (Γ := Γ) p, unit_positive (Γ := Γ) q]
    using [A', B', D, GaussianNamedSmallPerturbationTransport.budgetNumerator,
      GaussianNamedSmallPerturbationTransport.budgetDenominator]

/-- The base interval for the original rational ordinate uses this
quadratic variation at the literal phase precisions. -/
theorem sample_base_interval (p q N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den)
    (room : Γ ⊢[PRAAx] le (baseIntervalNumerator N M tpos tneg) (den*N)) :
    let A := baseIntervalNumerator N M tpos tneg
    let B := den*N
    Γ ⊢[PRAAx] distanceBounded (sample p M tpos tneg den) (sample q N tpos tneg den)
      (A*(B+A)*unit p*unit q+(B*B)*(unit p+unit q)) ((B*B)*unit p*unit q) :=
  sample_of_difference_envelope p q M tpos tneg den N tpos tneg den _ _ _
    (by ipra_le! with [hN, hNM]) (.andI hN hden) (by ipra_pos [hden, hN]) room
    (base_interval_exponent_envelope N M tpos tneg den hN hNM hden)

def stepBudget (p N tpos tneg den : PTm n) : PTm n :=
  num 9*Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)*unit p+num 16*(den*N)

def stepDenominator (p N den : PTm n) : PTm n := num 8*(den*N)*unit p

ipra_subst stepBudget [Foundations.GapDecision.subst_zabs, ZT.subst]
ipra_subst stepDenominator

private theorem step_den_positive (p N den : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hden : Γ ⊢[PRAAx] le one den) : Γ ⊢[PRAAx] le one (stepDenominator p N den) := by
  ipra_pos [hN, hden, unit_positive (Γ := Γ) p] using [stepDenominator]

/-- One original phase step above N uses a fixed budget based on N.
The interval length is supplied by the eventual finite sum. -/
theorem one_base_step (p N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M)
    (hden : Γ ⊢[PRAAx] le one den)
    (small : Γ ⊢[PRAAx] le (num 8*Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)) (den*N)) :
    Γ ⊢[PRAAx] distanceBounded (sample p (succ M) tpos tneg den) (sample p M tpos tneg den)
      (stepBudget p N tpos tneg den) (stepDenominator p N den) := by
  let A := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
  let B := den*N
  let D := den*M
  let U := unit p
  let W := baseIntervalNumerator M (succ M) tpos tneg
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos [hden, hN]
  have hM : Γ ⊢[PRAAx] le one M := by ipra_le! with [hN, hNM]
  have bd : Γ ⊢[PRAAx] le B D := mul_le_mul_left den hNM
  have a : Γ ⊢[PRAAx] le (num 8*A) D := le_trans small bd
  have diff : Γ ⊢[PRAAx] monus (succ M) M ≐ one :=
    (congrMonus (by ipra_ring) (.eqRefl _)).eqTrans (add_monus' _ _)
  have readA : Γ ⊢[PRAAx] W ≐ A := (congrMul (.eqRefl A) diff).eqTrans (Common.mul_one_right _)
  have room : Γ ⊢[PRAAx] le W D :=
    le_congr readA.eqSymm (.eqRefl _)
      (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right A (Common.one_le_succ (num 7)))) a)
  have raw := sample_base_interval p p M (succ M) tpos tneg den hM (le_succ_self M) hden room
  have inner : Γ ⊢[PRAAx] le (num 8*(D+A)) (num 9*D) := by ipra_le! with [a]
  have coreBound : Γ ⊢[PRAAx] le ((A*(D+A)*U*U)*(num 8*B*U)) ((num 9*A*U)*((D*D)*U*U)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (A*U*U*U) (Common.mul_le_mul bd inner))
  ipra_radius_mono raw with [readA, coreBound, hB, hden, hM, unit_positive (Γ := Γ) p]
    using [A, B, D, U, W, stepBudget, stepDenominator]

private def intervalLaw (p N tpos tneg den h : PTm n) : Fm PTm n :=
  distanceBounded (sample p (N+h) tpos tneg den) (sample p N tpos tneg den)
    (h*stepBudget p N tpos tneg den) (stepDenominator p N den)

ipra_subst intervalLaw [ComplexPhase.subst_sample]

private theorem interval_zero (p N tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] intervalLaw p N tpos tneg den zero := by
  have e : Γ ⊢[PRAAx] sample p N tpos tneg den ≐ sample p (N+zero) tpos tneg den := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, (add_zero N).eqSymm, .eqRefl tpos, .eqRefl tneg, .eqRefl den]
      using [ComplexPhase.subst_sample]
  have d := step_den_positive p N den hN hden
  ipra_metric_chain [e, GaussianRationalPowerDifference.distance_refl_zero _ _ d] with [d]

private theorem interval_succ (p N tpos tneg den h : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hden : Γ ⊢[PRAAx] le one den)
    (small : Γ ⊢[PRAAx] le (num 8*Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)) (den*N))
    (prev : Γ ⊢[PRAAx] intervalLaw p N tpos tneg den h) :
    Γ ⊢[PRAAx] intervalLaw p N tpos tneg den (succ h) := by
  have e : Γ ⊢[PRAAx] sample p (succ (N+h)) tpos tneg den ≐ sample p (N+succ h) tpos tneg den := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, (add_succ N h).eqSymm, .eqRefl tpos, .eqRefl tneg, .eqRefl den]
      using [ComplexPhase.subst_sample]
  have d := step_den_positive p N den hN hden
  ipra_metric_chain [e, one_base_step p N (N+h) tpos tneg den hN (le_add_right _ _) hden small, prev] with [d]

/-- On the original base interval a small one-step ratio gives a
nine-eighths bound for the accumulated phase variation, plus the
rounding cost of the exact finite sequence at the common clock. -/
theorem sample_base_interval_linear (p N h tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hden : Γ ⊢[PRAAx] le one den)
    (small : Γ ⊢[PRAAx] le (num 8*Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)) (den*N)) :
    Γ ⊢[PRAAx] distanceBounded (sample p (N+h) tpos tneg den) (sample p N tpos tneg den)
      (h*stepBudget p N tpos tneg den) (stepDenominator p N den) := by
  let s (z : PTm n) := Syn.shift z
  have all : Γ ⊢[PRAAx] .all (intervalLaw (s p) (s N) (s tpos) (s tneg) (s den) (var 0)) := by
    ipra_qfind [s, subst_intervalLaw]
    · exact interval_zero p N tpos tneg den hN hden
    · have sm : Γ.map Fm.shift ⊢[PRAAx] le
          (num 8*Foundations.GapDecision.zabs (⟨s tpos,s tneg⟩ : ZT (n+1))) (s den*s N) := by
        simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num,
          Foundations.GapDecision.subst_zabs,ZT.subst,PTm.subst_monus] using small.shift
      exact interval_succ _ _ _ _ _ _ (Order.shift_one_le hN).wk (Order.shift_one_le hden).wk sm.wk Prf.hyp0
  change Γ ⊢[PRAAx] intervalLaw p N tpos tneg den h
  simpa only [s, subst_intervalLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseQuadraticVariation
