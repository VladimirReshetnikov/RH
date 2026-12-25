import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsIntegerCompanion
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedRadicalTable

/-! # Integral coefficient columns and insertion into a power block

The polynomial representation lists the coefficients in descending
order. Reading them in ascending order and inserting the result into
a single block both preserve the denominator-one test. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsIntegerScalars (integerEntries)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMultiplicationMatrix (slot_range)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at integer_identity integer_kron integer_mul)
open RationalLatticeBox (integer_column)
open RationalPowerColumn (ascending ascending_at subst_ascending)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h b N P d s G : PTm n}

theorem RationalPowerColumn.integerRows_eq (G h : PTm n) :
    integerRows G h zero = integerRect G h one := by
  simp only [integerRows,integerEntries,integerRect,integerRow,cell,Syn.shift,subst_entry,one,
    ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ]

theorem RationalPowerColumn.integer_ascending (g : Γ ⊢[PRAAx] integerRows G h zero) :
    Γ ⊢[PRAAx] integerRect (ascending G h) h one := by
  rw [integerRows_eq] at g
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [g] using [subst_integerRect,subst_denominatorOf,subst_cell,subst_ascending]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_denominatorOf,subst_cell]
  ipra_rw [ascending_at _ hi] using [subst_denominatorOf]
  exact integer_at g (slot_range _ _ hi) (le_refl one)

theorem RationalFirstBlock.block_integer (h : PTm n) (hs : Γ ⊢[PRAAx] lt s N)
    (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] integerRect (block N h s) d h := by
  have col := integer_kron (integer_column (integer_identity N) hs) (integer_identity h)
  ipra_rw [one_mul h] at col using [subst_integerRect]
  ipra_rw [dim] using [subst_integerRect]
  exact col

namespace CyclotomicPowerColumn

theorem integer_basis (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] integerRows (basis h b) h zero := by
  rw [RationalPowerColumn.integerRows_eq]
  exact integer_column (integer_identity h) (slot_range h b hb)

theorem integer_intoBlock (hs : Γ ⊢[PRAAx] lt s N) (dim : Γ ⊢[PRAAx] d ≐ N * phi P)
    (g : Γ ⊢[PRAAx] integerRows G (phi P) zero) :
    Γ ⊢[PRAAx] integerRect (intoBlock N P d s G) d one :=
  integer_mul (RationalFirstBlock.block_integer _ hs dim) (RationalPowerColumn.integer_ascending g)

#print axioms RationalPowerColumn.integerRows_eq
#print axioms RationalPowerColumn.integer_ascending
#print axioms RationalFirstBlock.block_integer
#print axioms integer_basis
#print axioms integer_intoBlock

end CyclotomicPowerColumn
end LeanProofs.IPRA.Analysis
