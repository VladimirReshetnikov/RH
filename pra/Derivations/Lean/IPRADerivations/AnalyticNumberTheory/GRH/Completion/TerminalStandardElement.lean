import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGram

/-! Integrality of F,D,G,Z gives an integral action for the
corrected element D G^u Z, for every number u of auxiliary columns.
It suffices to inspect the four original lists of coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula BFm)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)
open RationalSupMetric (denominatorOf)
open TerminalCorrectedElement (matrix)
open private integral_bit from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedCompanion
open TerminalLocalCompanion (rows subst_rows)
open TerminalLocalConstant (constant lookup)
open TerminalLocalRemainder (iterate start advance subst_iterate shape)
open TerminalLocalCoefficient (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def check (p F m : PTm n) : BFm n :=
  .all m (.not (.eq (rem (denominatorOf (cell (Syn.shift F) (var 0) zero)) (Syn.shift p)) zero))

private theorem formula_check (p F m : PTm n) : formula (check p F m) = rows p F m := rfl

private theorem initial (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rows p (constant scalarOne m) m := by
  unfold rows
  ipra_enter [hi] with [hp] using [Fermat.subst_prime]
  exact transfer _ (lookup _ _ _ hi) (integral_bit _ _ _ hp)

theorem power (p F G m u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (g : Γ ⊢[PRAAx] rows p G m) :
    Γ ⊢[PRAAx] rows p (iterate F G m scalarOne u) m := by
  let W := iterate (Syn.shift F) (Syn.shift G) (Syn.shift m) scalarOne (var 0)
  let S := check (Syn.shift p) W (Syn.shift m)
  have all : Γ ⊢[PRAAx] .all (rows (Syn.shift p) W (Syn.shift m)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,W,formula_check,subst_rows,subst_iterate,RationalGaussianEmbedding.subst_scalarOne,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      ipra_rw [start F G m scalarOne] using [subst_rows]
      exact initial p m hp
    · simp only [S,W,formula_check,subst_rows,subst_iterate,RationalGaussianEmbedding.subst_scalarOne,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,hm,len,hf,hg,f,g] using
        [Fermat.subst_prime,subst_rows,subst_rowShape,subst_length]
      ipra_rw [advance (Syn.shift F) (Syn.shift G) (Syn.shift m) scalarOne (var 0)] using [subst_rows]
      exact remainder _ _ _ _ _ hp hm len hf (shape _ _ _ _ _) hg f ih g
  ipra_elim all at u using [W,subst_rows,subst_iterate]

theorem corrected (p F D G Z m u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (d : Γ ⊢[PRAAx] rows p D m)
    (g : Γ ⊢[PRAAx] rows p G m) (z : Γ ⊢[PRAAx] rows p Z m) :
    Γ ⊢[PRAAx] integralMatrix p (matrix F D G Z m u) m := by
  have a := power p F G m u hp hm len hf hg f g
  have b := remainder _ _ _ _ _ hp hm len hf hd (shape _ _ _ _ _) f d a
  have c := remainder _ _ _ _ _ hp hm len hf (product_remainder_shape _ _ _ _) hz f b z
  exact TerminalLocalStandard.matrix _ _ _ _ hp hm hf (product_remainder_shape _ _ _ _) f c

theorem original (a : TerminalCorrectedGram.Data n) (p r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (f : Γ ⊢[PRAAx] rows p a.F a.degree) (d : Γ ⊢[PRAAx] rows p a.D a.degree)
    (g : Γ ⊢[PRAAx] rows p a.G a.degree) (z : Γ ⊢[PRAAx] rows p a.Z a.degree) :
    Γ ⊢[PRAAx] integralMatrix p (a.A r) a.degree :=
  corrected p a.F a.D a.G a.Z a.degree (a.auxiliary r) hp hm
    (Foundations.MasterCertificate.sequence_length _ _ _) (TerminalCrossScalar.shaped _ _)
    (TerminalCrossScalar.ready _ _ _ _ _ hm).andE₂.andE₂
    (TerminalCrossScalar.shaped _ _) (TerminalCrossScalar.shaped _ _) f d g z

#print axioms power
#print axioms original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardProduct
