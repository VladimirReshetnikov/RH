import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleLiftProduct
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeRanks

/-! # Reading the product after adjoining an identity block

The tuple width and the size of the first block may come from
different expressions for the same number. Keep the two tuple
codes unchanged while transporting the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (localPack subst_localPack)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (intertwinesAt subst_intertwinesAt transAt eqAt)
open RationalSplitColumn (readRow subst_readRow intertwines_readRow_border)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m w r h f t u j L B D V : PTm n}

def borderAction (p w r h L V t j : PTm n) :=
  let A := slotMatrix p w t j
  localPack p one w w A ≐ slotWord p w t j ⋏
    intertwinesAt p one (readRow (w+r) h L) (blockDiagMat A (identityMat r) w r) V (w+r) ((w+r)*h)

ipra_subst borderAction [subst_localPack,subst_slotMatrix,subst_slotWord,subst_intertwinesAt,
  subst_readRow,subst_blockDiagMat,subst_identityMat]

theorem coded_border (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] codedAction p w h L B t j)
    (e : Γ ⊢[PRAAx] matEq V (blockDiagMat B (identityMat (r*h)) (w*h) (r*h))
      ((w+r)*h) ((w+r)*h)) :
    Γ ⊢[PRAAx] borderAction p w r h L V t j := by
  have a := intertwines_readRow_border r hp x.andE₂.andE₂.andE₁
  exact .andI x.andE₂.andE₂.andE₂ (transAt hp
    (eqAt hp (matMul_congr_right (readRow (w+r) h L) _ _ _ e)) a)

open Simultaneous (left right move total)

theorem moved_tuples {q i k : PTm n} (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q)
    (g : Γ ⊢[PRAAx] lt i (total p q m f)) (a : Γ ⊢[PRAAx] lt k (total p q m f)) :
    let l := fun v => left q m f (Simultaneous.code p q m f v)
    let r := fun v => right q m f (Simultaneous.code p q m f v)
    let b := move false p q m f i k
    Γ ⊢[PRAAx] l b ≐ Tuple.translate false p m f (l i) (l k) ⋏
      r b ≐ Tuple.translate false q m f (r i) (r k) := by
  dsimp only
  ipra_rw [Simultaneous.code_move false hp hq g a] using [Simultaneous.subst_left,Simultaneous.subst_right]
  exact Simultaneous.translate_read false hq (Simultaneous.code_valid g) (Simultaneous.code_valid a)

theorem border_product {v : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p) (a : Γ ⊢[PRAAx] Tuple.valid p m f t)
    (b : Γ ⊢[PRAAx] Tuple.valid p m f u) (hj : Γ ⊢[PRAAx] lt j f)
    (x : Γ ⊢[PRAAx] codedAction p m h L B t j) (y : Γ ⊢[PRAAx] codedAction p m h L D u j)
    (product : Γ ⊢[PRAAx] v ≐ Tuple.translate false p m f t u) (dim : Γ ⊢[PRAAx] m ≐ w)
    (e : Γ ⊢[PRAAx] matEq V (blockDiagMat (matMul B D (w*h) (w*h) (w*h))
      (identityMat (r*h)) (w*h) (r*h)) ((w+r)*h) ((w+r)*h)) :
    Γ ⊢[PRAAx] borderAction p w r h L V v j := by
  have prod := coded_product hp hm room a b hj x y
  ipra_rw [← product,dim] at prod using [subst_codedAction,subst_matMul]
  exact coded_border hp prod e

#print axioms subst_borderAction
#print axioms coded_border
#print axioms moved_tuples
#print axioms border_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
