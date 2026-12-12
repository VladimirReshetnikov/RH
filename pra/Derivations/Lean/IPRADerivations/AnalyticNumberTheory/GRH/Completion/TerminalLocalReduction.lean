import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalBasis

/-! Integrality through the monic Horner remainder. The incoming
polynomial may have any degree and only its own coefficient list
is tested. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape row_shape_at)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup pad_lookup pad_coefficient_after)
open RationalPolynomialMonicCompanionGaussianEmbedding (normalizedRow normalized_length)
open RationalPolynomialConstantInjectionGaussianEmbedding (inject subst_inject constantRow
  constant_last constant_other coefficient_lookup)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (stage subst_stage stage_zero stage_succ
  stage_computed_shape zeroRows zero_rows_lookup width advance subst_advance)
open RationalSupMetric (denominatorOf)
open TerminalLocalCompanion (rows subst_rows get)
open TerminalLocalCoefficient (transfer integer scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem term (p C m r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length C ≐ one)
    (h : Γ ⊢[PRAAx] integral p (entry C zero)) :
    Γ ⊢[PRAAx] integral p (entry (constantRow C m zero zero r) zero) := by
  ipra_by_cases e : succ r ≐ m with *
  · have lengthOne := (zero_add _).eqTrans ((normalized_length C).eqTrans len)
    have read := (entry_congr (constant_last C m zero zero r e) (.eqRefl zero)).eqTrans
      ((pad_lookup _ _ _ (le_congr (.eqRefl _) lengthOne.eqSymm (le_refl one))).eqTrans
      ((pad_coefficient_after _ _ _ (le_refl _)).eqTrans (entry_congr (.eqRefl _) (monus_self _))))
    exact transfer _ read (scale _ _ _ _ hp (integer _ _ hp) h
      (le_congr (.eqRefl _) len.eqSymm (le_refl _)))
  · have small : neg (succ r ≐ m) :: Γ ⊢[PRAAx] lt zero (succ (zero+zero)) :=
      (succ_monus_succ _ _).eqTrans (zero_le _)
    exact transfer _ ((entry_congr (constant_other C m zero zero r e) (.eqRefl zero)).eqTrans
      (zeros_lookup _ _ small)) (integer _ _ hp)

theorem insert (p C m R : PTm n) (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length C ≐ one)
    (h : Γ ⊢[PRAAx] integral p (entry C zero)) (v : Γ ⊢[PRAAx] rows p R m) :
    Γ ⊢[PRAAx] rows p (inject R C m zero zero) m := by
  unfold rows
  ipra_enter [hr] with [hp,len,h,v] using [Fermat.subst_prime,subst_integral,subst_length,subst_entry,subst_rows]
  exact transfer _ (coefficient_lookup _ _ _ _ _ _ _ hr (zero_le _))
    (integral_add _ _ _ hp (get _ _ _ _ v hr) (term _ _ _ _ hp len h))

theorem empty (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rows p (zeroRows m zero) m := by
  unfold rows
  ipra_enter [hr] with [hp] using [Fermat.subst_prime]
  exact transfer _ ((entry_congr (zero_rows_lookup _ _ _ hr) (.eqRefl zero)).eqTrans
    (zeros_lookup one zero (le_refl one))) (integer _ _ hp)

def progress (p F H m L j : PTm n) :=
  le j L ⟶ rows p (stage F H m zero zero j) m

ipra_subst progress [subst_rows,subst_stage]

private def check (p F H m L j : PTm n) : BFm n :=
  .imp (.le j L) (.all m (.not (.eq (rem (denominatorOf
    (cell (Syn.shift (stage F H m zero zero j)) (var 0) zero)) (Syn.shift p)) zero)))

private theorem formula_check (p F H m L j : PTm n) :
    formula (check p F H m L j) = progress p F H m L j := rfl

private theorem step (p F H m L j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hH : Γ ⊢[PRAAx] rowShape H L zero) (f : Γ ⊢[PRAAx] rows p F m)
    (h : Γ ⊢[PRAAx] rows p H L) (ih : Γ ⊢[PRAAx] progress p F H m L j) :
    Γ ⊢[PRAAx] progress p F H m L (succ j) := by
  have w : Γ ⊢[PRAAx] width zero zero j ≐ zero := by unfold width; ipra_ring
  have d : Γ ⊢[PRAAx] succ j*zero ≐ zero := by ipra_ring
  have shape := stage_computed_shape (Γ := Γ) F H m zero zero j
  ipra_rw [w] at shape using [subst_rowShape]
  have transition := stage_succ (Γ := Γ) F H m zero zero j
  unfold advance at transition
  ipra_rw [w,d] at transition using [subst_inject,RationalPolynomialMonicCompanionGaussianEmbedding.subst_companion]
  unfold progress
  ipra_rw [transition] using [subst_rows]
  ipra_enter [hj] with [hp,hm,hF,hH,f,h,ih,shape]
  have next := TerminalLocalCompanion.advance _ _ _ _ hp hm hF shape f
    (ih.impE (le_trans (le_succ_self _) hj))
  exact insert _ _ _ _ hp (row_shape_at _ _ _ _ hH hj) (get _ _ _ _ h hj) next

theorem output (p F H m L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hH : Γ ⊢[PRAAx] rowShape H L zero) (f : Γ ⊢[PRAAx] rows p F m) (h : Γ ⊢[PRAAx] rows p H L) :
    Γ ⊢[PRAAx] rows p (stage F H m zero zero L) m := by
  let S := check (Syn.shift p) (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift L) (var 0)
  have all : Γ ⊢[PRAAx] .all (progress (Syn.shift p) (Syn.shift F) (Syn.shift H)
      (Syn.shift m) (Syn.shift L) (var 0)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,formula_check,subst_progress,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold progress
      ipra_rw [stage_zero F H m zero zero] using [subst_rows]
      exact .impI (empty _ _ hp.wk)
    · simp only [S,formula_check,subst_progress,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,hm,hF,hH,f,h] using [subst_progress,Fermat.subst_prime,subst_rowShape,subst_rows]
      exact step _ _ _ _ _ _ hp hm hF hH f h ih
  have out : Γ ⊢[PRAAx] progress p F H m L L := by ipra_elim all at L using [subst_progress]
  exact out.impE (le_refl _)

#print axioms output

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalReduction
