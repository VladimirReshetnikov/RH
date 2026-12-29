import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalArrowSupport

/-! # Constructing the normalizing matrix for reversible counts

Divide each row of W first by its degree and then by the mass of
its ordinary count list. If the supported targets of every move
agree in degree and weight with its source and have the required
ordinary mass, this gives an explicit solution to E Z = W. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open RationalDivision (reciprocal subst_reciprocal reciprocal_congr rationalEq_of_eq)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalRowLookup (assembleRows subst_assembleRows assembleRows_row)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f o h d y : PTm 2} {W r K x i j u w : PTm n}

def degreeRow (h : PTm 2) : PTm 2 :=
  let K := fstT (var 1)
  let W := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  scaleMat (reciprocal (natCode (inst2 h (var 0) x))) (nextRow W (var 0) K) one K

def degreeQuotient (h : PTm 2) (W r K x : PTm n) :=
  assembleRows (degreeRow h) r K (pairT K (pairT W x))

def countNormalizer (f o h : PTm 2) (W r K x : PTm n) :=
  massQuotient f o (degreeQuotient h W r K x) r K x

ipra_subst degreeQuotient [subst_assembleRows,subst_pairT]
ipra_subst countNormalizer [subst_massQuotient,subst_degreeQuotient]

theorem degreeQuotient_row (h : PTm 2) (W K x : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] matEq (nextRow (degreeQuotient h W r K x) i K)
      (scaleMat (reciprocal (natCode (inst2 h i x))) (nextRow W i K) one K) one K := by
  refine matEq_trans (assembleRows_row (degreeRow h) K (pairT K (pairT W x)) hi) (matEq_of_eq ?_)
  ipra_eval! [degreeRow,subst_scaleMat,subst_reciprocal,subst_natCode,subst_inst2,subst_nextRow]

def balancedMove (f o h : PTm 2) (W r K i u x : PTm n) :=
  le one (ap2 (sumF f) r u) ⋏
    Fm.all (lt (var 0) (Syn.shift r) ⟶ neg (inst2 f (var 0) (Syn.shift u) ≐ zero) ⟶
      let a := var 0
      let z := Syn.shift x
      let m := Syn.shift K
      let V := Syn.shift W
      ap2 (sumF f) (Syn.shift r) (Syn.shift u) ≐ ap2 (sumF f) (Syn.shift r) (inst2 o a z) ⋏
      inst2 h a z ≐ inst2 h (Syn.shift i) z ⋏
      matEq (nextRow V a m) (nextRow V (Syn.shift i) m) one m)

ipra_subst balancedMove [Syn.shift_subst,Syn.subst_shift,subst_ap2,subst_inst2,subst_matEq,subst_nextRow]

theorem balancedMove.support (h₀ : Γ ⊢[PRAAx] balancedMove f o h W r K i u x) :
    Γ ⊢[PRAAx] rawSupport f o (degreeQuotient h W r K x)
      (scaleMat (reciprocal (natCode (inst2 h i x))) (nextRow W i K) one K) r K u x := by
  unfold rawSupport
  ipra_enter [hj,nz] using [subst_supportedValue,subst_inst2,subst_degreeQuotient,subst_scaleMat,
    subst_reciprocal,subst_natCode,subst_nextRow]
  ipra_obtain ⟨mass,deg,row⟩ := (h₀.andE₂.allOpen.wk2.impE hj).impE nz
  exact .andI mass (matEq_trans (degreeQuotient_row h _ _ _ hj)
    (scaleMat_congr_matEq (rationalEq_of_eq (reciprocal_congr (natCode_congr deg))) row))

def balancedMoves (f o h d : PTm 2) (W r K i w x : PTm n) :=
  Fm.all (lt (var 0) (inst2 h (Syn.shift i) (Syn.shift x)) ⟶
    balancedMove f o h (Syn.shift W) (Syn.shift r) (Syn.shift K) (Syn.shift i)
      (inst2 d (var 0) (Syn.shift w)) (Syn.shift x))

def balancedCounts (f o h d y : PTm 2) (W r K x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    le one (inst2 h (var 0) (Syn.shift x)) ⋏
    balancedMoves f o h d (Syn.shift W) (Syn.shift r) (Syn.shift K) (var 0)
      (inst2 y (var 0) (Syn.shift x)) (Syn.shift x))

ipra_subst balancedMoves [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_balancedMove]
ipra_subst balancedCounts [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_balancedMoves]

theorem balancedMoves.raw (m : Γ ⊢[PRAAx] balancedMoves f o h d W r K i w x) :
    Γ ⊢[PRAAx] rawRows f o d (degreeQuotient h W r K x)
      (scaleMat (reciprocal (natCode (inst2 h i x))) (nextRow W i K) one K) (inst2 h i x) r K w x := by
  unfold rawRows
  ipra_enter [ha] using [subst_rawSupport,subst_ap2,subst_inst2,subst_degreeQuotient,
    subst_scaleMat,subst_reciprocal,subst_natCode,subst_nextRow]
  have move := m.allOpen.wk.impE ha
  exact .andI move.andE₁ (balancedMove.support move)

theorem balancedCounts.normalized (m : Γ ⊢[PRAAx] balancedCounts f o h d y W r K x) :
    Γ ⊢[PRAAx] normalizedCounts f d h y (countMatrix f d h y r r x)
      (countNormalizer f o h W r K x) W r r K x := by
  apply countValues.counts
  unfold countValues
  ipra_enter [hi] using [subst_normalizedOnRows,subst_countNormalizer,subst_inst2,subst_scaleMat,
    subst_reciprocal,subst_natCode,subst_nextRow]
  have v := m.allOpen.wk.impE hi
  exact .andI v.andE₁ (rawRows.normalize (balancedMoves.raw v.andE₂))

theorem balancedCounts.product (m : Γ ⊢[PRAAx] balancedCounts f o h d y W r K x) :
    Γ ⊢[PRAAx] matEq W (matMul (countMatrix f d h y r r x)
      (countNormalizer f o h W r K x) r r K) r K :=
  normalizedCounts.product (balancedCounts.normalized m)

#print axioms degreeQuotient_row
#print axioms balancedMove.support
#print axioms balancedMoves.raw
#print axioms balancedCounts.normalized
#print axioms balancedCounts.product

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
