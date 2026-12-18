import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Vectors.RationalNullColumn
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRepresentation
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers

/-! A rank deficit for multiplication by G yields a rational polynomial
B with a specified coefficient equal to one and G B = 0 modulo F.
The product is the actual rational monic remainder, and zero is
tested on the represented values of all m coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalQuotientKernel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot_range slot_complement)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalHorner (qzero)
open GaussianScalarColumnSelection (cell_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open RationalScalarRows (rows)
open RationalMonicAction (action)
open RationalColumnComposition (first join restrict at_first)
open RationalSquareComposition (lift mul)
open RationalMonicReadback (first_cell)
open RationalMonicRepresentation (read read_at represented first_column)
open RationalNullColumn (deficient column position hit vanishes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zeroAt (G m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  embed (cell (Syn.shift G) (var 0) zero) ≐ qzero)

def test (F G m : PTm n) := deficient (multiplicationMatrix F G m) m
def polynomial (A m : PTm n) := rows (read (column A m) m) m
def witness (F G m : PTm n) := polynomial (multiplicationMatrix F G m) m

ipra_subst zeroAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst test
ipra_subst polynomial [RationalScalarRows.subst_rows]
ipra_subst witness

theorem at_cell (G m i : PTm n) (h : Γ ⊢[PRAAx] zeroAt G m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (cell G i zero) ≐ qzero := by
  ipra_elim h at i with [hi] using [zeroAt]

theorem nonzero (A m : PTm n) (h : Γ ⊢[PRAAx] deficient A m) :
    Γ ⊢[PRAAx] neg (zeroAt (polynomial A m) m) := by
  have t := hit A m h
  have hs := slot_range m (position A m) t.andE₁
  have hc := slot_complement m (position A m) t.andE₁
  have e := (embed_congr ((read_at (column A m) m _ hs).eqTrans
    (cell_congr (.eqRefl _) hc (.eqRefl zero)))).eqTrans t.andE₂
  exact .impI (gaussian_one_nonzero.impE (e.eqSymm.wk.eqTrans
    (at_cell (polynomial A m) m _ Prf.hyp0 hs.wk)))

theorem read_product (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    let A := multiplicationMatrix F G m
    Γ ⊢[PRAAx] first (action F (productRemainder F G (witness F G m) m) m)
      (mul (lift A m) (lift (column A m) m) m) m := by
  intro A
  let Y := witness F G m
  have comp := RationalSquareComposition.compose (RationalSquareComposition.symm (represented F G m hm hf hg))
    (RationalSquareComposition.refl (action F Y m) m)
  have right := RationalColumnComposition.compose (lift A m) (first_column (Γ := Γ) F (column A m) m)
  exact join (restrict (RationalMonicAction.product F G Y m hm len hf)) (join (restrict comp) right)

theorem annihilates (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (h : Γ ⊢[PRAAx] test F G m) :
    Γ ⊢[PRAAx] zeroAt (productRemainder F G (witness F G m) m) m := by
  have mapped := read_product F G m hm len hf hg
  unfold zeroAt
  ipra_enter [hi] with [mapped,h]
  ipra_scope i sh Δ shifting [F,G,m]
  have hs := slot_range m' i hi
  exact (first_cell F' (productRemainder F' G' (witness F' G' m') m') m' i hi).eqSymm.eqTrans
    ((at_first mapped hs).eqTrans (vanishes (multiplicationMatrix F' G' m') m' _ h hs))

#print axioms nonzero
#print axioms annihilates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalQuotientKernel

namespace LeanProofs.IPRA.Analysis.RationalMonicKernel

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalQuotientKernel
  (zeroAt test polynomial witness subst_zeroAt subst_test subst_polynomial subst_witness at_cell
    nonzero read_product annihilates)

end LeanProofs.IPRA.Analysis.RationalMonicKernel
