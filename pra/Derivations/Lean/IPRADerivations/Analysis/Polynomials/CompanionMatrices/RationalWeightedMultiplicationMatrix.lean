import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalWeightedScalar
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedCompanion
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralMultiplicationMatrix

/-! A local multiplier c on the field element is sufficient in every
column of the norm matrix, so c^m suffices for its rational norm. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedStandard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape row_shape_at)
open GaussianPolynomialMultiplicationMatrix (bound slot slot_range)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalScalarPowerGaussianEmbedding (power)
open RationalGaussianEmbedding (scalarZero)
open RationalMonicScalarNorm (multiplicationMatrix multiplication_matrix_entry norm)
open RationalPolynomialGaussianEmbedding (evaluate horner horner_zero horner_succ subst_horner)
open RationalPolynomialMonicCompanionGaussianEmbedding (companion subst_companion)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding (stage stage_shape stage_succ stage_zero subst_stage)
open RationalSupMetric (denominatorOf)
open RationalIntegralBuffers (integer)
open RationalIntegralMultiplicationMatrix (shape)
open RationalWeightedLocal (weighted subst_weighted congr empty)
open RationalWeightedCompanion (rows subst_rows get base advance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (p c F G m j : PTm n) := rows p c (stage F G m zero zero j) m
ipra_subst column [subst_rows,subst_stage]

private def check (p c F G m j : PTm n) : BFm n :=
  .all m (.not (.eq (rem (denominatorOf (multiply (Syn.shift c) (cell (Syn.shift (stage F G m zero zero j))
    (var 0) zero))) (Syn.shift p)) zero))

private theorem formula_check (p c F G m j : PTm n) :
    formula (check p c F G m j) = column p c F G m j := rfl

private theorem step (p c F G m j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m) (h : Γ ⊢[PRAAx] column p c F G m j) :
    Γ ⊢[PRAAx] column p c F G m (succ j) := by
  have width : Γ ⊢[PRAAx] bound zero zero j ≐ zero := by unfold bound; ipra_ring
  unfold column
  ipra_rw [stage_succ F G m zero zero j,width] using [subst_rows,subst_companion]
  exact advance _ _ _ _ _ hp hm hF (shape F G m j hm hF hG) f h

theorem columns (p c F G m j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m) (g : Γ ⊢[PRAAx] rows p c G m) :
    Γ ⊢[PRAAx] column p c F G m j := by
  let S := check (Syn.shift p) (Syn.shift c) (Syn.shift F) (Syn.shift G) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (column (Syn.shift p) (Syn.shift c) (Syn.shift F) (Syn.shift G) (Syn.shift m) (var 0)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,formula_check,subst_column,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold column
      ipra_rw [stage_zero F G m zero zero] using [subst_rows]
      exact base _ _ _ _ hp hG g
    · simp only [S,formula_check,subst_column,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,hm,hF,hG,f] using [subst_column,Fermat.subst_prime,subst_rowShape,subst_rows,RationalIntegralCompanion.subst_rows]
      exact step _ _ _ _ _ _ hp hm hF hG f ih
  ipra_elim all at j using [subst_column]

theorem at_zero (p c C : PTm n) (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length C ≐ one)
    (hc : Γ ⊢[PRAAx] weighted p c (entry C zero)) :
    Γ ⊢[PRAAx] weighted p c (evaluate C scalarZero) := by
  have atOne : Γ ⊢[PRAAx] evaluate C scalarZero ≐ horner C scalarZero one := by
    ipra_congr (horner (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl C,.eqRefl scalarZero,len] using [evaluate,subst_horner]
  have hz : Γ ⊢[PRAAx] weighted p c scalarZero := empty _ _ hp
  exact congr _ (.eqRefl _) (atOne.eqTrans (horner_succ C scalarZero zero))
    (RationalWeightedLocal.sum _ _ _ _ hp (RationalWeightedLocal.right _ _ _ _ hp
      (congr _ (.eqRefl _) (horner_zero _ _) hz) (integer _ _ hp)) hc)

theorem matrix (p c F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m) (g : Γ ⊢[PRAAx] rows p c G m) :
    Γ ⊢[PRAAx] RationalWeightedScalar.matrix p c (multiplicationMatrix F G m) m := by
  unfold RationalWeightedScalar.matrix RationalWeightedScalar.row
  ipra_enter [hr,hj] with [hp,hm,hF,hG,f,g] using [Fermat.subst_prime,subst_rowShape,subst_rows,RationalIntegralCompanion.subst_rows]
  ipra_scope [r,j] sh Δ shifting [F,G,m]
  have hs := slot_range m' r hr
  have col := columns _ _ _ _ _ j hp hm hF hG f g
  exact congr _ (.eqRefl _) (multiplication_matrix_entry F' G' m' r j hr hj)
    (at_zero _ _ _ hp (row_shape_at _ _ _ _ (shape _ _ _ j hm hF hG) hs) (get _ _ _ _ _ col hs))

theorem integral_norm (p c F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m) (g : Γ ⊢[PRAAx] rows p c G m) :
    Γ ⊢[PRAAx] weighted p (power c m) (norm F G m) :=
  RationalWeightedScalar.output _ _ _ _ hp (matrix _ _ _ _ _ hp hm hF hG f g)

#print axioms integral_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedStandard

namespace LeanProofs.IPRA.Analysis.RationalWeightedMultiplicationMatrix

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedStandard
  (column subst_column columns at_zero matrix integral_norm)

end LeanProofs.IPRA.Analysis.RationalWeightedMultiplicationMatrix
