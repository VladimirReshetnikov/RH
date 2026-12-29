import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSplitRecords
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMassPoints

/-! # Scalar evaluation of the split records

A position consists of a row and a piece address. The row supplies
a signature and a polynomial, the address supplies the three piece
parameters, and the mark selects the coefficient. Reading the sum
needs no validity hypothesis on the table or centrality of the weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open PackedRectangle (pieceDepth subst_pieceDepth pieceLimit subst_pieceLimit signatureArgs
  subst_signatureArgs signatureWeight splitData subst_splitData splitKey subst_splitKey
  splitMark subst_splitMark)
open Primes (prime)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum termwiseEq subst_term sum_ext)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal subst_condVal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m : PTm n}

def splitPoint (F D G B : PTm 2) (p a m L x u C X i w : PTm n) :=
  let b := splitData G B p a m L x i
  let c := condVal (splitMark G p a m L x i w) C scalarZero
  let t := signatureArgs p (a+pieceDepth a) (pieceDepth a) m (m+a) (splitKey G p a m x i) u
  multiply c (unitPiece F (signatureWeight D) p a m (fstT b) (fstT (sndT b))
    (fstT w) (fstT (sndT w)) (sndT (sndT w)) X t)

def splitPointTerms (F D G B : PTm 2) : PTm 2 :=
  let s := fstT (fstT (var 1))
  let t := sndT (fstT (var 1))
  let p := fstT (fstT s)
  let a := sndT (fstT s)
  let m := fstT (sndT s)
  let limit := pieceLimit p a m
  splitPoint F D G B p a m (sndT (sndT s)) (fstT t) (fstT (sndT t)) (sndT (sndT t))
    (sndT (var 1)) (quo (var 0) limit) (rem (var 0) limit)

def splitSum (F D G B : PTm 2) (p a m L x u C X : PTm n) :=
  sum (splitPointTerms F D G B) (L * pieceLimit p a m) (pairT (splitArgs p a m L x u C) X)

ipra_subst splitPoint [subst_multiply,subst_splitMark,subst_condVal,subst_scalarZero,subst_unitPiece,
  subst_fstT,subst_sndT,subst_splitData,subst_signatureArgs,subst_pieceDepth,subst_splitKey,subst_ap2]
ipra_subst splitSum [subst_sum,subst_pieceLimit,subst_pairT,subst_splitArgs]

theorem splitPointTerms_at (F D G B : PTm 2) (p a m L x u C X v : PTm n) :
    let b := pieceLimit p a m
    Γ ⊢[PRAAx] inst2 (splitPointTerms F D G B) v (pairT (splitArgs p a m L x u C) X) ≐
      splitPoint F D G B p a m L x u C X (quo v b) (rem v b) := by
  ipra_eval! [splitPointTerms,splitArgs,subst_splitPoint,subst_pieceLimit,subst_ap2]

theorem splitTerms_point (F D G B : PTm 2) (a L x u C X v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    let b := pieceLimit p a m
    Γ ⊢[PRAAx] massPoint F (unitDensity (signatureWeight D)) p m X
        (inst2 (splitTerms G B) v (splitArgs p a m L x u C)) ≐
      splitPoint F D G B p a m L x u C X (quo v b) (rem v b) := by
  dsimp only
  ipra_rw [splitTerms_at G B p a m L x u C v] using [subst_massPoint]
  exact signatureRecord_point F D a _ _ _ _ _ X _ u _ hp hm

theorem splitTerms_sum (F D G B : PTm 2) (a L x u C X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] massPointSum F (unitDensity (signatureWeight D)) (splitTerms G B) p m X
        (L * pieceLimit p a m) (splitArgs p a m L x u C) ≐
      splitSum F D G B p a m L x u C X := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [_hv] with [hp,hm] using [Fermat.subst_prime,subst_term,subst_rationalEq,subst_pieceLimit,
    subst_pairT,subst_splitArgs]
  ipra_scope v _ _ shifting [p,a,m,L,x,u,C,X]
  apply rationalEq_of_eq
  exact ipra_chain [massPointTerms_at F (unitDensity (signatureWeight D)) (splitTerms G B) p' m' X'
      (splitArgs p' a' m' L' x' u' C') v,
    splitTerms_point F D G B a' L' x' u' C' X' v hp hm,
    ← splitPointTerms_at F D G B p' a' m' L' x' u' C' X' v]

#print axioms splitPointTerms_at
#print axioms splitTerms_point
#print axioms splitTerms_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
