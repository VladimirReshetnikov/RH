import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralMatrixIteration
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDeterminantIteration
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalWeightedScalar

/-! A common local multiplier for a rational matrix raises to
the same power as the action. The product step uses integrality
of scaled dot products, with no nonsingularity requirement. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ}

namespace TerminalLocalProfile

def operator (A m F : PTm n) :=
  RationalDeterminantIteration.iterate A m RationalGaussianEmbedding.scalarOne F

end TerminalLocalProfile

namespace TerminalLocalConjugation

open TerminalLocalProfile (operator)
ipra_subst operator [RationalDeterminantIteration.subst_iterate,RationalGaussianEmbedding.subst_scalarOne]

end TerminalLocalConjugation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixProductDeterminant (product product_cell subst_product)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open RationalSupMetric (denominatorOf)
open RationalCompanionMatrix (unit integral_unit)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalProfile (operator)
open RationalWeightedConvolution (fold terms)
open RationalWeightedLocal (weighted subst_weighted congr ordinary)
open TerminalWeightedScalar (matrix row get subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem dot (p c d A B m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matrix p c A m) (b : Γ ⊢[PRAAx] matrix p d B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] weighted p (multiply c d) (cell (product A B m) i j) := by
  refine congr _ (.eqRefl _) (product_cell _ _ _ _ _ hi hj)
    (fold columnBody p (multiply c d) m (columnData B (entry A i) j) hp ?_)
  unfold terms
  ipra_enter [hk] with [hp,a,b,hi,hj] using [Fermat.subst_prime,subst_matrix,subst_weighted,
    subst_columnData,subst_entry,subst_multiply]
  have l := get _ _ _ _ _ _ a hi hk
  have r := get _ _ _ _ _ _ b hk hj
  have mul := RationalWeightedLocal.product _ _ _ _ _ hp l r
  exact congr _ (.eqRefl _) (column_body_at _ _ _ _) mul

theorem compose (p c d A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matrix p c A m) (b : Γ ⊢[PRAAx] matrix p d B m) :
    Γ ⊢[PRAAx] matrix p (multiply c d) (product A B m) m := by
  unfold matrix row
  ipra_enter [hi,hj] with [hp,a,b] using
    [Fermat.subst_prime,subst_matrix,subst_product,subst_multiply,subst_weighted]
  exact dot _ _ _ _ _ _ _ _ hp a b hi hj

theorem identity (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matrix p scalarOne (unit m) m := by
  unfold matrix row
  ipra_enter [hi,hj] with [hp] using [Fermat.subst_prime,subst_weighted]
  exact ordinary _ _ hp (RationalIntegralMatrixIteration.at_cell _ _ _ _ _ (integral_unit _ _ hp) hi hj)

private def schema (p c A m : PTm n) : BFm n :=
  .all m (.all (Syn.shift m) (.not (.eq (rem (denominatorOf
    (multiply (Syn.shift (Syn.shift c))
      (cell (Syn.shift (Syn.shift A)) (Syn.shift (var 0 : PTm (n+1))) (var 0))))
        (Syn.shift (Syn.shift p))) zero)))

private theorem schema_eq (p c A m : PTm n) : formula (schema p c A m) = matrix p c A m := rfl

theorem powered (p c A m P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matrix p c A m) :
    Γ ⊢[PRAAx] matrix p (power c P) (operator A m P) m := by
  let C := power (Syn.shift c) (var 0)
  let X := operator (Syn.shift A) (Syn.shift m) (var 0)
  let S := schema (Syn.shift p) C X (Syn.shift m)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,C,X,schema_eq,subst_matrix,subst_power,subst_operator,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold operator
      ipra_rw [power_zero c,RationalDeterminantIteration.start A m scalarOne] using [subst_matrix]
      exact identity p m hp
    · simp only [S,C,X,schema_eq,subst_matrix,subst_power,subst_operator,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,a] using [Fermat.subst_prime,subst_matrix]
      unfold operator
      ipra_rw [power_succ (Syn.shift c) (var 0),
        RationalDeterminantIteration.advance (Syn.shift A) (Syn.shift m) scalarOne (var 0)] using [subst_matrix]
      exact compose _ _ _ _ _ _ hp ih a
  ipra_elim all at P using [S,C,X,schema_eq,subst_matrix,subst_power,subst_operator]

#print axioms compose
#print axioms powered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPower

namespace LeanProofs.IPRA.Analysis.RationalWeightedPower

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalProfile (operator)
export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalConjugation (subst_operator)
export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPower (compose identity powered)

end LeanProofs.IPRA.Analysis.RationalWeightedPower
