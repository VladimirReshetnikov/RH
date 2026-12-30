import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAssembleRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndividualRows

/-! # A rectangular matrix assembled from weighted sums of rows

The row count hᵢ in the i-th sum is allowed to vary. Right
multiplication passes through the assembly, so the summands may
be evaluated first, then combined with the original weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalMatrixValuation (nextRow_mul)
open RationalRowLookup (assembleRows subst_assembleRows assembleRows_at assembleRows_row)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h w E F : PTm 2} {s m x i j Y k : PTm n}

def rowBody (h w E : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  matMul (inst2 w (var 0) x) (inst2 E (var 0) x) one (inst2 h (var 0) x) (fstT (var 1))

def combine (h w E : PTm 2) (s m x : PTm n) :=
  assembleRows (rowBody h w E) s m (pairT m x)

ipra_subst combine [subst_assembleRows,subst_pairT]

theorem rowBody_at (h w E : PTm 2) (i m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody h w E) i (pairT m x) ≐
      matMul (inst2 w i x) (inst2 E i x) one (inst2 h i x) m := by
  ipra_eval! [rowBody,subst_matMul,subst_inst2]

theorem combine_at (h w E : PTm 2) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (combine h w E s m x) i j ≐
      cell (matMul (inst2 w i x) (inst2 E i x) one (inst2 h i x) m) zero j :=
  (assembleRows_at (rowBody h w E) (pairT m x) hi hj).eqTrans
    (cell_congr (rowBody_at h w E i m x) (.eqRefl _) (.eqRefl _))

theorem combine_row (h w E : PTm 2) (m x : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] matEq (nextRow (combine h w E s m x) i m)
      (matMul (inst2 w i x) (inst2 E i x) one (inst2 h i x) m) one m :=
  matEq_trans (assembleRows_row (rowBody h w E) m (pairT m x) hi)
    (matEq_of_eq (rowBody_at h w E i m x))

theorem combine_apply (h w E : PTm 2) (m x Y k : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    let r := inst2 h i x
    Γ ⊢[PRAAx] matEq (nextRow (matMul (combine h w E s m x) Y s m k) i k)
      (matMul (inst2 w i x) (matMul (inst2 E i x) Y r m k) one r k) one k :=
  ipra_chain matEq_trans [matEq_symm (nextRow_mul _ _ _ _ hi),
    matMul_congr_left Y one m k (combine_row h w E m x hi),matMul_assoc _ _ Y one _ m k]

def sameRows (A B s k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    matEq (nextRow (Syn.shift A) (var 0) (Syn.shift k))
      (nextRow (Syn.shift B) (var 0) (Syn.shift k)) one (Syn.shift k))

ipra_subst sameRows [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_nextRow]

theorem matEq_of_sameRows {A B : PTm n} (h : Γ ⊢[PRAAx] sameRows A B s k) :
    Γ ⊢[PRAAx] matEq A B s k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_sameRows,subst_cell,subst_rationalEq]
  refine rationalEq_trans (rationalEq_of_eq (nextRow_entry _ _ hj).eqSymm) ?_
  refine rationalEq_trans ?_ (rationalEq_of_eq (nextRow_entry _ _ hj))
  refine matEq_at ?_ (zero_lt_succ zero) hj
  ipra_elim h at (var 1) with [hi] using [sameRows,subst_matEq,subst_nextRow]

def factors (h E F : PTm 2) (s m x Y k d L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := (var 0 : PTm (n+1))
    let r := inst2 h i (Syn.shift x)
    matEq (matMul (inst2 E i (Syn.shift x)) (Syn.shift Y) r (Syn.shift m) (Syn.shift k))
      (matMul (inst2 F i (Syn.shift x)) (Syn.shift L) r (Syn.shift d) (Syn.shift k))
        r (Syn.shift k))

ipra_subst factors [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_matEq,subst_matMul]

theorem combine_factor {d L : PTm n} (w : PTm 2)
    (e : Γ ⊢[PRAAx] factors h E F s m x Y k d L) :
    Γ ⊢[PRAAx] matEq (matMul (combine h w E s m x) Y s m k)
      (matMul (combine h w F s d x) L s d k) s k := by
  apply matEq_of_sameRows
  unfold sameRows
  ipra_enter [hi] using [subst_matMul,subst_combine,subst_nextRow,subst_matEq]
  ipra_scope i sh Δ shifting [m,x,Y,k,d,L]
  exact ipra_chain matEq_trans [combine_apply h w E m' x' Y' k' hi,
    matMul_congr_right _ _ _ _ (e.allOpen.wk.impE hi),
    matEq_symm (combine_apply h w F d' x' L' k' hi)]

#print axioms rowBody_at
#print axioms combine_at
#print axioms combine_row
#print axioms combine_apply
#print axioms matEq_of_sameRows
#print axioms combine_factor

end LeanProofs.IPRA.Analysis.RationalRowProducts
