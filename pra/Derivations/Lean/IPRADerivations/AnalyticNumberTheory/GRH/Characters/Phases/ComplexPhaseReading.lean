import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicLogReading
import IPRADerivations.Analysis.Exponential.StandardGaussianExponential

/-!
# Standard-model reading of the complex phase sampler
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic
open StandardGaussian (readGaussian readGaussian_congr readGaussian_inst2 readInteger readInteger_nat
  readGaussianInteger_neg readGaussianInteger_code read_code_fraction_model)
open GaussianRationalHorner (represents)
open Filter
open scoped BigOperators

export StandardGaussian (read_qadd read_qmul read_qone)
alias read_inst2 := StandardGaussian.readGaussian_inst2
export StandardGaussianExponential (read_recode read_power read_scalarSum read_scalar_cutoff_error)
export ComplexExponentialTaylor (tendsto_moving_taylor_exp)

variable {k : Nat}

/-- The exact Gaussian value of the phase's signed rational constant. -/
noncomputable def phaseCoefficient (tpos tneg den : Nat) : ℂ :=
  -Complex.I * Complex.ofReal (((tpos : ℝ) - (tneg : ℝ)) / (den : ℝ))

/-- Read the original coded multiplier as `-i` times the signed rational exponent. -/
theorem read_coefficient (tpos tneg den : PTm k) (e : Fin k → Nat) (hden : 0 < termValue den e) :
    readGaussian (ComplexPhase.coefficient tpos tneg den) e =
      phaseCoefficient (termValue tpos e) (termValue tneg e) (termValue den e) := by
  have rule : ([] : List (Fm PTm k)) ⊢[PRAAx] le one den ⟶
      represents (ComplexPhase.coefficient tpos tneg den)
        (ComplexLogarithmRemainder.neg (ComplexPhase.numerator tpos tneg)) den :=
    .impI (ComplexPhase.coefficient_represents tpos tneg den Prf.hyp0)
  have h := naturalTerms_sound rule e (by simp) ((holds_le _ _ e).2 hden)
  rw [read_code_fraction_model _ _ _ e h hden, readGaussianInteger_neg, ComplexPhase.numerator,
    readGaussianInteger_code, readInteger_nat, eval_zero, Nat.cast_zero, readInteger, phaseCoefficient]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, neg_div]

/-- The precision of the actual logarithm observation used in one phase sample. -/
def logQueryPrecision (p N tpos tneg den : PTm k) : PTm k :=
  ComplexPhase.logClock (GaussianRadiusExponentialName.inputPrecision
    (ComplexPhase.radius N tpos tneg den) p) N tpos tneg den

/-- The number of Taylor terms used by the actual sample. -/
def sampleCutoff (p N tpos tneg den : PTm k) : PTm k :=
  succ (GaussianRadiusExponentialName.index (ComplexPhase.radius N tpos tneg den) p)

/-- Read the exact phase sample as a moving Taylor prefix at the actual log observation. -/
theorem read_sample (p N tpos tneg den : PTm k) (e : Fin k → Nat) (hden : 0 < termValue den e) :
    let z := readGaussian (ComplexPhase.logSample (logQueryPrecision p N tpos tneg den) N) e *
      phaseCoefficient (termValue tpos e) (termValue tneg e) (termValue den e)
    readGaussian (ComplexPhase.sample p N tpos tneg den) e =
      ∑ i ∈ Finset.range (termValue (sampleCutoff p N tpos tneg den) e), z ^ i / (i.factorial : ℂ) := by
  rw [readGaussian_congr e (ComplexPhase.sample_finite p N tpos tneg den), read_scalarSum,
    read_recode, read_qmul, read_coefficient _ _ _ _ hden, sampleCutoff, eval_succ, logQueryPrecision]

private theorem logQueryPrecision_ge (p N tpos tneg den : PTm k) (e : Fin k → Nat) :
    termValue p e ≤ termValue (logQueryPrecision p N tpos tneg den) e := by
  simp only [logQueryPrecision, ComplexPhase.logClock, GaussianFastValueCut.exponent,
    GaussianRadiusExponentialName.inputPrecision, eval_add]
  omega

private theorem sampleCutoff_ge (p N tpos tneg den : PTm k) (e : Fin k → Nat) :
    termValue p e ≤ termValue (sampleCutoff p N tpos tneg den) e := by
  rw [sampleCutoff, GaussianRadiusExponentialName.index, StandardGaussianExponential.eval_lastIndex_succ,
    eval_add p (num 4)]
  omega

/-- The standard Gaussian values of the literal phase sampler. -/
noncomputable def standardSample (p N tpos tneg den : Nat) : ℂ :=
  readGaussian (ComplexPhase.sample (var 0 : PTm 5) (var 1) (var 2) (var 3) (var 4)) ![p,N,tpos,tneg,den]

/-- The original primitive-recursive sampler converges to `exp (-i t log N)` in the standard model. -/
theorem standardSample_tendsto_exp (N tpos tneg den : Nat) (hN : 0 < N) (hden : 0 < den) :
    Tendsto (fun p => standardSample p N tpos tneg den) atTop
      (nhds (Complex.exp (phaseCoefficient tpos tneg den * Complex.ofReal (Real.log N)))) := by
  let P : PTm 5 := var 0
  let X : PTm 5 := var 1
  let A : PTm 5 := var 2
  let B : PTm 5 := var 3
  let D : PTm 5 := var 4
  let e (p : Nat) : Fin 5 → Nat := ![p,N,tpos,tneg,den]
  let l (p : Nat) := termValue (logQueryPrecision P X A B D) (e p)
  let K (p : Nat) := termValue (sampleCutoff P X A B D) (e p)
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_mono (fun p => show p ≤ l p from logQueryPrecision_ge P X A B D (e p)) tendsto_id
  have hK : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun p => show p ≤ K p from sampleCutoff_ge P X A B D (e p)) tendsto_id
  let L (p : Nat) := readGaussian (ComplexPhase.logSample (logQueryPrecision P X A B D) X) (e p)
  have hL : Tendsto L atTop (nhds (Complex.ofReal (Real.log N))) := by
    refine ((HarmonicLogReading.logSample_tendsto_log N hN).comp hl).congr (fun p => ?_)
    have h := readGaussian_inst2 (ComplexPhase.logSample (var 0 : PTm 2) (var 1))
      (logQueryPrecision P X A B D) X (e p)
    simpa only [inst2, ComplexPhase.subst_logSample, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.comp_apply, eval_var, P, X, e, l, L] using h.symm
  rw [_root_.mul_comm (phaseCoefficient tpos tneg den)]
  have h := tendsto_moving_taylor_exp (hL.mul (tendsto_const_nhds (x := phaseCoefficient tpos tneg den))) hK
  refine h.congr (fun p => ?_)
  exact (read_sample P X A B D (e p) (show 0 < termValue D (e p) from hden)).symm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseReading
