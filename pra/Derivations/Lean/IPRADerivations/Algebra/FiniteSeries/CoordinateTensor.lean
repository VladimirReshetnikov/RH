import IPRADerivations.Algebra.FiniteSeries.Coefficients
import IPRADerivations.Algebra.FiniteAlgebra.RationalVectorSum
import IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAlgebra

/-! # Finite series with residue coordinates

Linear operations use the residue coordinates directly. For multiplication
it suffices that the live output coordinates agree with the proposed tensor
on all input vectors. This does not require equality of the stored tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold (residueVectorSumFold)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAlgebra
  (productVector subst_productVector product_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts
  (equalResidueSlice product_coordinate_congr_residue_slice)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

theorem product_vector_entry_of_slice {n : ℕ} {Γ : List (Fm PTm n)} (q m T U A B l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l m)
    (h : Γ ⊢[PRAAx] equalResidueSlice q m l T U) :
    Γ ⊢[PRAAx] entry (productVector q T m A B) l ≐ entry (productVector q U m A B) l :=
  (product_vector_at _ _ _ _ _ _ hl).eqTrans
    ((product_coordinate_congr_residue_slice _ _ _ _ _ _ _ _ _ hq
      (.allI (.impI (.eqRefl _))) (.allI (.impI (.eqRefl _))) h).eqTrans
      (product_vector_at _ _ _ _ _ _ hl).eqSymm)

class CoordinateCoefficients [Coefficients] where
  coordinate_zero {n : ℕ} (q m : PTm n) : coeffZero q m = digitRows q m zero
  coordinate_scale {n : ℕ} (q m a A : PTm n) : coeffScale q m a A = scalarVector q m a A
  coordinate_add {n : ℕ} (q m A B : PTm n) : coeffAdd q m A B = sumVector q m A B
  coordinate_sum {n : ℕ} (f : PTm 2) (q m N x : PTm n) :
    coeffSum f q m N x = residueVectorSumFold f q m N x

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def tensorRow (q m R S T A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    entry (coeffMul (Syn.shift q) (Syn.shift m) (Syn.shift R) (Syn.shift S)
      (Syn.shift A) (Syn.shift B)) (var 0) ≐
      entry (productVector (Syn.shift q) (Syn.shift T) (Syn.shift m)
        (Syn.shift A) (Syn.shift B)) (var 0))
omit [Coefficients] in
ipra_subst tensorRow [Syn.subst_shift,Syn.shift_subst,subst_entry]

def tensorLeft (q m R S T A : PTm n) :=
  Fm.all (tensorRow (Syn.shift q) (Syn.shift m) (Syn.shift R) (Syn.shift S)
    (Syn.shift T) (Syn.shift A) (var 0))
omit [Coefficients] in
ipra_subst tensorLeft [Syn.subst_shift,Syn.shift_subst,subst_tensorRow]

def tensorModel (q m R S T : PTm n) :=
  Fm.all (tensorLeft (Syn.shift q) (Syn.shift m) (Syn.shift R) (Syn.shift S)
    (Syn.shift T) (var 0))
omit [Coefficients] in
ipra_subst tensorModel [Syn.subst_shift,Syn.shift_subst,subst_tensorLeft]

theorem tensor_model_row (q m R S T A B : PTm n)
    (h : Γ ⊢[PRAAx] tensorModel q m R S T) :
    Γ ⊢[PRAAx] tensorRow q m R S T A B := by
  have left : Γ ⊢[PRAAx] tensorLeft q m R S T A := by
    ipra_elim h at A using [tensorModel,subst_tensorLeft]
  ipra_elim left at B using [tensorLeft,subst_tensorRow]

theorem cleared_tensor_mul {p k c d m R S T X Y A B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B) :
    Γ ⊢[PRAAx] clearedTable p k (c*d) m (rationalProduct T m X Y)
      (coeffMul (pw p k) m R S A B) := by
  have h := tensor_model_row _ _ _ _ _ A B ht
  refine cleared_product_table _ _ _ _ _ _ _ _ _ _ _ hp hx hy ?_
  ipra_enter [hl] using [subst_coeffMul,pw]
  have e := h.allOpen.wk.impE hl
  simp only [Syn.shift,pw,subst_ap2] at e
  exact e.eqTrans (product_vector_at _ _ _ _ _ _ hl)

#print axioms product_vector_entry_of_slice
#print axioms tensor_model_row
#print axioms cleared_tensor_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
