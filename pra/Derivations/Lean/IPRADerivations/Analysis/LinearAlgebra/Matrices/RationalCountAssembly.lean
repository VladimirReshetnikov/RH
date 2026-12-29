import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAssembleRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountFactors

/-! # Constructing matrices of natural count totals

A source supplies the number of count rows and the data used to
read them. Assemble their total into a single row for that source.
The analogous label reader uses one common number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalDivision (reciprocal subst_reciprocal)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalRowLookup (assembleRows subst_assembleRows assembleRows_at assembleRows_row)
open RationalRowSampling (ones subst_ones)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f d h y V : PTm 2}
  {i j M r K x Z W F T k u z H N : PTm n}

def countReader (f d h y : PTm 2) : PTm 2 :=
  let r := fstT (var 1)
  let x := sndT (var 1)
  let H := inst2 h (var 0) x
  matMul (ones H) (naturalRows f d H r (inst2 y (var 0) x)) one H r

def countMatrix (f d h y : PTm 2) (M r x : PTm n) :=
  assembleRows (countReader f d h y) M r (pairT r x)

ipra_subst countMatrix [subst_assembleRows,subst_pairT]

theorem countReader_at (f d h y : PTm 2) (i r x : PTm n) :
    let H := inst2 h i x
    Γ ⊢[PRAAx] inst2 (countReader f d h y) i (pairT r x) ≐
      matMul (ones H) (naturalRows f d H r (inst2 y i x)) one H r := by
  dsimp only
  ipra_eval! [countReader,subst_matMul,subst_ones,subst_naturalRows,subst_inst2]

theorem countMatrix_row (f d h y : PTm 2) (r x : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    let H := inst2 h i x
    Γ ⊢[PRAAx] matEq (nextRow (countMatrix f d h y M r x) i r)
      (matMul (ones H) (naturalRows f d H r (inst2 y i x)) one H r) one r :=
  matEq_trans (assembleRows_row (countReader f d h y) r (pairT r x) hi)
    (matEq_of_eq (countReader_at f d h y i r x))

theorem countMatrix_at (f d h y : PTm 2) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (countMatrix f d h y M r x) i j ≐
      natCode (ap2 (sumF (naturalRowsColumn f d)) (inst2 h i x) (pairT j (inst2 y i x))) :=
  ipra_chain [assembleRows_at (countReader f d h y) (pairT r x) hi hj,
    cell_congr (countReader_at f d h y i r x) (.eqRefl zero) (.eqRefl j),
    ones_naturalRows_at f d _ _ hj]

def countValues (f d h y : PTm 2) (Z W M r K x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let H := inst2 h (var 0) (Syn.shift x)
    let l := Syn.shift K
    let U := scaleMat (reciprocal (natCode H)) (nextRow (Syn.shift W) (var 0) l) one l
    le one H ⋏ normalizedOnRows f d (Syn.shift Z) U H (Syn.shift r) l (inst2 y (var 0) (Syn.shift x)))

ipra_subst countValues [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_normalizedOnRows,
  subst_scaleMat,subst_reciprocal,subst_natCode,subst_nextRow]

theorem countValues.counts (values : Γ ⊢[PRAAx] countValues f d h y Z W M r K x) :
    Γ ⊢[PRAAx] normalizedCounts f d h y (countMatrix f d h y M r x) Z W M r K x := by
  unfold normalizedCounts
  ipra_enter [hi] using [subst_normalizedCountRow,subst_countMatrix,subst_inst2]
  have v := values.allOpen.wk.impE hi
  exact .andI v.andE₁ (.andI (countMatrix_row f d h y _ _ hi) v.andE₂)

def labelRow (f d y : PTm 2) : PTm 2 :=
  let r := fstT (var 1)
  let H := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  matMul (ones H) (naturalRows f d H r (inst2 y (var 0) z)) one H r

theorem labelRow_at (f d y : PTm 2) (i r H z : PTm n) :
    Γ ⊢[PRAAx] inst2 (labelRow f d y) i (pairT r (pairT H z)) ≐
      matMul (ones H) (naturalRows f d H r (inst2 y i z)) one H r := by
  ipra_eval! [labelRow,subst_matMul,subst_ones,subst_naturalRows,subst_inst2]

def labelValues (V f d y : PTm 2) (F W T k u z H r N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let m := Syn.shift N
    let U := matMul (Syn.shift W)
      (matMul (inst2 V (var 0) (Syn.shift u)) (Syn.shift T) m m m) one m m
    normalizedOnRows f d (Syn.shift F) U (Syn.shift H) (Syn.shift r) m (inst2 y (var 0) (Syn.shift z)))

ipra_subst labelValues [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_normalizedOnRows,subst_matMul]

theorem labelValues.factors (values : Γ ⊢[PRAAx] labelValues V f d y F W T k u z H r N) :
    Γ ⊢[PRAAx] normalizedFactors (labelRow f d y) V f d y F W T k (pairT r (pairT H z)) u z H r N := by
  unfold normalizedFactors
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_inst2,subst_pairT,subst_normalizedOnRows,
    subst_ones,subst_naturalRows]
  exact .andI (matEq_of_eq (labelRow_at f d y _ _ _ _)) (values.allOpen.wk.impE hi)

#print axioms countReader_at
#print axioms countMatrix_row
#print axioms countMatrix_at
#print axioms countValues.counts
#print axioms labelRow_at
#print axioms labelValues.factors

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
