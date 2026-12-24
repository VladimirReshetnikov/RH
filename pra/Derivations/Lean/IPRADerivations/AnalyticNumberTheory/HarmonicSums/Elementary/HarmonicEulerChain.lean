import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEulerChain
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicErrorBudget

/-! # Finite Euler chains with harmonic errors

For q = 2 + g(i) the matrix approximation at step i is allowed an
entrywise error U/(2^V q). A bound on the multiplicity of g and a dyadic
cutoff now suffice to control all accumulated errors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.Foundations.NaturalHistogram (count subst_count)
open DeterminantErrorSchedule (exponent mass)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalPermutationSum (boundedRange)
open QuadraticProduct (amplifier amplifier_at)
open RationalArgmin (rationalEq rationalLE reflexive)
open RationalArithmetic (multiply)
open RationalFiniteProduct (product)
open RationalGaussianEmbedding (scalarOne)
open RationalPermutationMatrix (eulerFactor approximation fixesAll eulerStep euler_chain)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open ReciprocalError (loss loss_at)

def localFactor (M : PRAModel) (x : M.V) (S T c r B q U D : PTm 1) : Prop :=
  ∃ (p : PTm 2) (z u v : PTm 1),
    boundedRange p r z ∈ theory M x ∧ le one v ∈ theory M x ∧ le u v ∈ theory M x ∧
    approximation (eulerFactor p r z (fraction u (q*v))) S T r B U (D*q) ∈ theory M x ∧
    (rationalEq (fraction (pw (succ (q*q)) r) (pw (q*q) r)) c ∈ theory M x ∨
      fixesAll p r z ∈ theory M x ∧
      rationalEq (fraction (pw (pred q*v + monus v u) r) (pw (q*v) r)) c ∈ theory M x)

variable {M : PRAModel} {x : M.V}

theorem localFactor.step {S T c r B U D i : PTm 1} {g : PTm 2}
    (h : localFactor M x S T c r B (succ (succ (inst2 g i (var 0)))) U D) :
    eulerStep M x S T (inst1 r (var 0)) c (inst2 (amplifier g r) i (var 0))
      (inst2 (loss g (sensitivity r B*U) D) i (var 0)) := by
  rw [amplifier_at,loss_at,inst1_var,inst1_var,inst1_var]
  obtain ⟨p,z,u,v,range,hv,hu,close,hc⟩ := h
  refine ⟨p,z,_,u,v,B,U,_,range,?_,hv,hu,close,?_,?_,hc⟩
  · ipra_derive []
    exact Common.one_le_succ _
  · ipra_derive []
    exact reflexive _
  · ipra_derive []
    exact reflexive _

theorem harmonic_euler_chain (S F g : PTm 2) (J r B m C d : PTm 1)
    (hm : le one m ∈ theory M x) (hd : le d C ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let K := sensitivity r B
    let V := exponent (pw two (d*r)) K C m
    let U := mass C m V
    let X := pw two (m*V)
    (∀ i, lt i J ∈ theory M x → lt (inst2 g i y) X ∈ theory M x) →
    (∀ t, lt t X ∈ theory M x → le (count g J y t) d ∈ theory M x) →
    (∀ i, lt i J ∈ theory M x → localFactor M x (inst2 S i y) (inst2 S (succ i) y)
      (inst2 F i y) r B (succ (succ (inst2 g i y))) U (pw two V)) →
    rationalLE scalarOne (scalarAbs (determinant (inst2 S J y) r)) ∈ theory M x →
    rationalLE (fraction one two)
      (multiply (product F J y) (scalarAbs (determinant (inst2 S zero y) r))) ∈ theory M x := by
  intro y K V U X fit cap steps last
  have allFit := (bounded_iff M x (lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift X)) trivial J).mpr
    (by simpa only [subst_lt,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using fit)
  have allCap := (bounded_iff M x (le (count g (Syn.shift J) (Syn.shift y) (var 0))
    (Syn.shift d)) trivial X).mpr (by
      simpa only [subst_le,subst_count,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using cap)
  have budget := ipra_fact [hm,hd,allFit,allCap] => error_budget g J r K m C d hm hd allFit allCap
  have links := fun i hi => (steps i hi).step
  have finish := euler_chain (S := S) (C := F) (A := amplifier g r)
    (E := loss g (K*U) (pw two V)) (N := r) (J := J) (y := var 0) links
    (by rw [inst1_var]; exact last) budget
  simpa only [inst1_var] using finish

#print axioms localFactor.step
#print axioms harmonic_euler_chain

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
