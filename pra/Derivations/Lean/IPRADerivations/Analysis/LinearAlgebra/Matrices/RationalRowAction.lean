import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowProducts

/-! # Acting on each row with a separate matrix

A family of right factors may depend on the output coordinate.
Factoring each table before summing lets the right factor act
on just the sum of the weighted left factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalRowLookup (assembleRows subst_assembleRows assembleRows_row)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h Q F S : PTm 2}
  {s r d x z i : PTm n}

def actionBody (S : PTm 2) : PTm 2 :=
  let i : PTm 2 := var 0
  let p : PTm 2 := var 1
  let r := fstT (sndT p)
  let d := fstT (sndT (sndT p))
  let z := sndT (sndT (sndT p))
  matMul (nextRow (fstT p) i r) (inst2 S i z) one r d

def actRows (S : PTm 2) (T s r d z : PTm n) :=
  assembleRows (actionBody S) s d (pairT T (pairT r (pairT d z)))

ipra_subst actRows [subst_assembleRows,subst_pairT]

theorem actionBody_at (S : PTm 2) (T i r d z : PTm n) :
    Γ ⊢[PRAAx] inst2 (actionBody S) i (pairT T (pairT r (pairT d z))) ≐
      matMul (nextRow T i r) (inst2 S i z) one r d := by
  ipra_eval! [actionBody,subst_matMul,subst_nextRow,subst_inst2]

theorem actRows_row (S : PTm 2) (T r d z : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] matEq (nextRow (actRows S T s r d z) i d)
      (matMul (nextRow T i r) (inst2 S i z) one r d) one d :=
  matEq_trans (assembleRows_row (actionBody S) d (pairT T (pairT r (pairT d z))) hi)
    (matEq_of_eq (actionBody_at S T i r d z))

def splitTables (h Q S F : PTm 2) (s r d x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := (var 0 : PTm (n+1))
    let b := inst2 h i (Syn.shift x)
    matEq (inst2 F i (Syn.shift x))
      (matMul (inst2 Q i (Syn.shift x)) (inst2 S i (Syn.shift z)) b (Syn.shift r) (Syn.shift d))
      b (Syn.shift d))

ipra_subst splitTables [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_matMul,subst_matEq]

theorem combine_split (w : PTm 2) (a : Γ ⊢[PRAAx] splitTables h Q S F s r d x z) :
    Γ ⊢[PRAAx] matEq (combine h w F s d x) (actRows S (combine h w Q s r x) s r d z) s d := by
  apply matEq_of_sameRows
  unfold sameRows
  ipra_enter [hi] using [subst_actRows,subst_combine,subst_nextRow,subst_matEq]
  ipra_scope i sh Δ shifting [x,r,d,z]
  exact ipra_chain matEq_trans [combine_row h w F d' x' hi,
    matMul_congr_right _ _ _ _ (a.allOpen.wk.impE hi),
    matEq_symm (matMul_assoc _ _ _ _ _ _ _),
    matMul_congr_left _ _ _ _ (matEq_symm (combine_row h w Q r' x' hi)),
    matEq_symm (actRows_row S _ r' d' z' hi)]

#print axioms actionBody_at
#print axioms actRows_row
#print axioms combine_split

end LeanProofs.IPRA.Analysis.RationalRowProducts
