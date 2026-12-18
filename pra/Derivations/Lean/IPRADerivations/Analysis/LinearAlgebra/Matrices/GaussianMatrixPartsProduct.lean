import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEnergy
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank
import IPRADerivations.Core.InductTactics

/-! # Rectangular Gaussian multiplication in rational coordinates

Split the dot product at every partial length into AC − BD and
AD + BC. The input coordinates may be noncanonical rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_dot_zero scalar_dot_succ)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open RationalAlgebra (add_shuffle add_congr negative_add)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply subst_add)
open RationalBlockTriangular (matAdd_at)
open RationalDivision (subtract subst_subtract subtract_congr subtract_self add_zero_right
  multiply_rationalEq_congr rationalEq_trans rationalEq_of_eq rationalEq_symm
  rationalEq_add_congr rationalEq_negative_congr)
open RationalFiniteSum (sum sum_succ subst_sum)
open RationalGaussianEmbedding (scalarZero scalar_recode_zero embed_zero)
open RationalGaussianRealPart (rational_sum_zero real_zero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_at)
open RationalRealification (productReal productImag subst_productReal subst_productImag)
open RationalStarAlgebraTraceForm (matMulSumBody inst2_matMulSumBody matMul_cell_eq_ratSum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U A B C D m k s i j : PTm n}

private def dot (X Y k i j : PTm n) :=
  sum matMulSumBody k (pairT X (pairT Y (pairT i j)))

private def splitDot (T U A B C D k i j : PTm n) :=
  fstT (scalarDot T U k i j) ≐ subtract (dot A C k i j) (dot B D k i j) ⋏
  sndT (scalarDot T U k i j) ≐ add (dot A D k i j) (dot B C k i j)

ipra_subst dot [subst_sum]
ipra_subst splitDot [subst_fstT,subst_sndT,subst_scalarDot,subst_add,subst_subtract,subst_dot]

private theorem dot_succ (X Y k i j : PTm n) :
    Γ ⊢[PRAAx] dot X Y (succ k) i j ≐ add (dot X Y k i j) (multiply (cell X i k) (cell Y k j)) :=
  (RationalFiniteSum.sum_succ _ _ _).eqTrans (add_congr (.eqRefl _) (inst2_matMulSumBody _ _ _ _ _))

private theorem split_zero (T U A B C D i j : PTm n) :
    Γ ⊢[PRAAx] splitDot T U A B C D zero i j := by
  have z := scalar_dot_zero (Γ := Γ) T U i j
  have zz : Γ ⊢[PRAAx] sndT (RationalGaussianEmbedding.embed scalarZero : PTm n) ≐ scalarZero :=
    snd_pair _ _
  exact .andI
    (((congrFst z).eqTrans real_zero).eqTrans (Prf.eqSymm
      ((subtract_congr (rational_sum_zero _ _) (rational_sum_zero _ _)).eqTrans (subtract_self _))))
    (((congrSnd z).eqTrans ((congrSnd embed_zero).eqSymm.eqTrans zz)).eqTrans (Prf.eqSymm
      ((add_congr (rational_sum_zero _ _) (rational_sum_zero _ _)).eqTrans
        ((add_zero_right _).eqTrans scalar_recode_zero))))

private theorem split_succ
    (h : Γ ⊢[PRAAx] splitDot T U A B C D k i j)
    (l : Γ ⊢[PRAAx] rationalEq (cell A i k) (fstT (cell T i k)) ⋏
      rationalEq (cell B i k) (sndT (cell T i k)))
    (r : Γ ⊢[PRAAx] rationalEq (cell C k j) (fstT (cell U k j)) ⋏
      rationalEq (cell D k j) (sndT (cell U k j))) :
    Γ ⊢[PRAAx] splitDot T U A B C D (succ k) i j := by
  have e := scalar_dot_succ (Γ := Γ) T U k i j
  have re : Γ ⊢[PRAAx] fstT (qmul (cell T i k) (cell U k j)) ≐
      subtract (multiply (cell A i k) (cell C k j)) (multiply (cell B i k) (cell D k j)) :=
    (fst_pair _ _).eqTrans (subtract_congr (multiply_rationalEq_congr l.andE₁ r.andE₁).eqSymm
      (multiply_rationalEq_congr l.andE₂ r.andE₂).eqSymm)
  have im : Γ ⊢[PRAAx] sndT (qmul (cell T i k) (cell U k j)) ≐
      add (multiply (cell A i k) (cell D k j)) (multiply (cell B i k) (cell C k j)) :=
    (snd_pair _ _).eqTrans (add_congr (multiply_rationalEq_congr l.andE₁ r.andE₂).eqSymm
      (multiply_rationalEq_congr l.andE₂ r.andE₁).eqSymm)
  refine .andI ?_ ?_
  · refine (congrFst e).eqTrans ((fst_pair _ _).eqTrans ((add_congr h.andE₁ re).eqTrans ?_))
    refine (add_shuffle _ _ _ _).eqTrans ?_
    exact (add_congr (.eqRefl _) (negative_add _ _).eqSymm).eqTrans
      (subtract_congr (dot_succ _ _ _ _ _).eqSymm (dot_succ _ _ _ _ _).eqSymm)
  · refine (congrSnd e).eqTrans ((snd_pair _ _).eqTrans ((add_congr h.andE₂ im).eqTrans ?_))
    exact (add_shuffle _ _ _ _).eqTrans
      (add_congr (dot_succ _ _ _ _ _).eqSymm (dot_succ _ _ _ _ _).eqSymm)

private theorem split_dot (left : Γ ⊢[PRAAx] parts T A B m k)
    (right : Γ ⊢[PRAAx] parts U C D k s) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] splitDot T U A B C D k i j := by
  unfold splitDot
  ipra_binduct_upto k using [subst_fstT,subst_sndT,subst_scalarDot,subst_subtract,subst_add,subst_dot]
  · exact split_zero _ _ _ _ _ _ _ _
  · ipra_step [ih,hk] with [left,right,hi,hj] using [subst_fstT,subst_sndT,subst_scalarDot,
      subst_subtract,subst_add,subst_dot,subst_parts]
    exact split_succ ih (parts_at left hi hk) (parts_at right hk hj)

theorem parts_product (left : Γ ⊢[PRAAx] parts T A B m k)
    (right : Γ ⊢[PRAAx] parts U C D k s) :
    Γ ⊢[PRAAx] parts (rightMap T U m k s) (productReal A B C D m k s)
      (productImag A B C D m k s) m s := by
  unfold parts columnParts
  ipra_enter [hj,hi] with [left,right] using [subst_rationalEq,subst_cell,subst_fstT,subst_sndT,
    subst_productReal,subst_productImag,subst_rightMap,subst_parts]
  ipra_scope i sh Δ
  have dotEq := split_dot left right hi hj
  have e := right_map_cell (Γ := Δ) (sh (Syn.shift T)) (sh (Syn.shift U)) _ (sh (Syn.shift k)) _ _ _ hi hj
  refine .andI ?_ ?_
  · refine rationalEq_trans (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj)) ?_
    refine rationalEq_trans ?_ (rationalEq_of_eq ((congrFst e).eqTrans dotEq.andE₁).eqSymm)
    exact rationalEq_add_congr (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hi hj)
      (rationalEq_negative_congr (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hi hj))
  · refine rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ _ _ _ _ hi hj)) ?_
    refine rationalEq_trans ?_ (rationalEq_of_eq ((congrSnd e).eqTrans dotEq.andE₂).eqSymm)
    exact rationalEq_add_congr (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hi hj)
      (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hi hj)

#print axioms parts_product

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
