import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralCompanion
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm

/-! The power basis is an integral lattice at every prime where the
two input coefficient lists are integral. This tests only the two
lists, independently of the number of columns in the norm matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalIntegralMultiplicationMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape row_shape_at)
open GaussianPolynomialMultiplicationMatrix (bound slot slot_range)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow determinant_integral integral_add integral_multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalMonicScalarNorm (multiplicationMatrix multiplication_matrix_entry norm)
open RationalPolynomialGaussianEmbedding (evaluate horner horner_zero horner_succ subst_horner)
open RationalPolynomialMonicCompanionGaussianEmbedding (companion subst_companion)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding (stage stage_shape stage_succ stage_zero subst_stage)
open RationalSupMetric (denominatorOf)
open RationalIntegralBuffers (integer transfer)
open RationalIntegralCompanion (rows subst_rows get base advance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (p F G m j : PTm n) := rows p (stage F G m zero zero j) m
ipra_subst column [subst_rows,subst_stage]

private def check (p F G m j : PTm n) : BFm n :=
  .all m (.not (.eq (rem (denominatorOf (cell (Syn.shift (stage F G m zero zero j))
    (var 0) zero)) (Syn.shift p)) zero))

private theorem formula_check (p F G m j : PTm n) :
    formula (check p F G m j) = column p F G m j := rfl

theorem shape (F G m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] rowShape (stage F G m zero zero j) m zero := by
  have width : Γ ⊢[PRAAx] bound zero zero j ≐ zero := by unfold bound; ipra_ring
  have out := stage_shape F G m zero zero j hm hF hG
  ipra_rw [width] at out using [subst_rowShape]
  exact out

private theorem step (p F G m j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (h : Γ ⊢[PRAAx] column p F G m j) :
    Γ ⊢[PRAAx] column p F G m (succ j) := by
  have width : Γ ⊢[PRAAx] bound zero zero j ≐ zero := by unfold bound; ipra_ring
  unfold column
  ipra_rw [stage_succ F G m zero zero j,width] using [subst_rows,subst_companion]
  exact advance _ _ _ _ hp hm hF (shape F G m j hm hF hG) f h

theorem columns (p F G m j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (g : Γ ⊢[PRAAx] rows p G m) :
    Γ ⊢[PRAAx] column p F G m j := by
  let S := check (Syn.shift p) (Syn.shift F) (Syn.shift G) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (column (Syn.shift p) (Syn.shift F) (Syn.shift G) (Syn.shift m) (var 0)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,formula_check,subst_column,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold column
      ipra_rw [stage_zero F G m zero zero] using [subst_rows]
      exact base _ _ _ hp hG g
    · simp only [S,formula_check,subst_column,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,hm,hF,hG,f] using [subst_column,Fermat.subst_prime,subst_rowShape,subst_rows]
      exact step _ _ _ _ _ hp hm hF hG f ih
  ipra_elim all at j using [subst_column]

theorem at_zero (p C : PTm n) (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length C ≐ one)
    (hc : Γ ⊢[PRAAx] integral p (entry C zero)) :
    Γ ⊢[PRAAx] integral p (evaluate C scalarZero) := by
  have atOne : Γ ⊢[PRAAx] evaluate C scalarZero ≐ horner C scalarZero one := by
    ipra_congr (horner (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl C,.eqRefl scalarZero,len] using [evaluate,subst_horner]
  have hz : Γ ⊢[PRAAx] integral p scalarZero := integer _ _ hp
  exact transfer _ (atOne.eqTrans (horner_succ C scalarZero zero))
    (integral_add _ _ _ hp (integral_multiply _ _ _ hp (transfer _ (horner_zero _ _) hz) hz) hc)

theorem matrix (p F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (g : Γ ⊢[PRAAx] rows p G m) :
    Γ ⊢[PRAAx] integralMatrix p (multiplicationMatrix F G m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hr,hj] with [hp,hm,hF,hG,f,g] using [Fermat.subst_prime,subst_rowShape,subst_rows]
  ipra_scope [r,j] sh Δ shifting [F,G,m]
  have hs := slot_range m' r hr
  have col := columns _ _ _ _ j hp hm hF hG f g
  exact transfer _ (multiplication_matrix_entry F' G' m' r j hr hj)
    (at_zero _ _ hp (row_shape_at _ _ _ _ (shape _ _ _ j hm hF hG) hs) (get _ _ _ _ col hs))

theorem integral_norm (p F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (g : Γ ⊢[PRAAx] rows p G m) :
    Γ ⊢[PRAAx] integral p (norm F G m) :=
  determinant_integral _ _ _ hp (matrix _ _ _ _ hp hm hF hG f g)

#print axioms integral_norm

end LeanProofs.IPRA.Analysis.RationalIntegralMultiplicationMatrix
