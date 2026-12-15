import IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAlgebra
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMultiplicity
import IPRADerivations.Foundations.PowerDigit

/-! # A multiplication table for the cyclic algebra with X^m = 1

Encode the vector for X^i X^j by the binary digits of the single
power at position (i+j) mod m. The tensor is independent of the
prime, the reduction precision and the input coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (power_digit)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthResidueAlgebra (productVector product_vector_at subst_productVector)
open TerminalJetResidueProducts (equalResidueSlice product_coordinate_congr_residue_slice)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cyclicBody : PTm 3 :=
  digitRows two (var 2) (pw two (rem (var 0 + var 1) (var 2)))

def cyclicTensor (m : PTm n) := table cyclicBody m m m
ipra_subst cyclicTensor [subst_table]

theorem cyclic_tensor_at (m i j l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] basisProductEntry (cyclicTensor m) i j l ≐ eqb l (rem (i+j) m) := by
  have h : Γ ⊢[PRAAx] cell (cyclicTensor m) i j ≐ digitRows two m (pw two (rem (i+j) m)) := by
    simpa only [cyclicTensor,cyclicBody,inst3,subst_digitRows,pw,rem,subst_ap2,PTm.subst_add,
      two,one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using table_lookup cyclicBody m m m i j hi hj
  exact (entry_congr h (.eqRefl l)).eqTrans
    ((digit_rows_at _ _ hl).eqTrans (power_digit _ _ _ (le_refl two)))

theorem cyclic_product_table (p k c d m T X Y A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B)
    (ht : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      equalResidueSlice (Syn.shift (pw p k)) (Syn.shift m) (var 0) (Syn.shift T)
        (cyclicTensor (Syn.shift m)))) :
    Γ ⊢[PRAAx] clearedTable p k (c*d) m (rationalProduct (cyclicTensor m) m X Y)
      (productVector (pw p k) T m A B) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine cleared_product_table _ _ _ _ _ _ _ _ _ _ _ hp hx hy ?_
  ipra_enter [hl] with [pos] using [subst_productVector,subst_cyclicTensor]
  have e := ht.allOpen.wk.impE hl
  simp only [Syn.shift,pw,subst_ap2] at e
  exact (product_vector_at _ _ _ _ _ _ hl).eqTrans
    (product_coordinate_congr_residue_slice _ _ _ _ _ _ _ _ _ pos
      (.allI (.impI (.eqRefl _))) (.allI (.impI (.eqRefl _))) e)

#print axioms cyclic_tensor_at
#print axioms cyclic_product_table

end LeanProofs.IPRA.Algebra.FiniteAlgebra
