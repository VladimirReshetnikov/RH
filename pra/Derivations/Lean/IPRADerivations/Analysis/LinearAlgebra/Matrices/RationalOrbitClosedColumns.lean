import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitIdeal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleSpan
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDivision

/-! # Two-sided orbits of a seed table closed under translation

Allow the seed columns to be listed in a different order from the rows.
When translating the rows just permutes these columns, any matrix
annihilating the seeds also annihilates the projector onto their ideal. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation permutes_relative relativeIndex_at
    restoreIndex)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (image annihilate)
open RationalIndependentColumns (column_mul)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec colVec_at colVec_congr_matEq subst_colVec)
open RationalPermutationSum (permutes subst_permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {α τ : PTm 2}
  {q p d f W N u z i j a b S l : PTm n}

def orbitClosedAt (α : PTm 2) (W N u z i j a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (cell (Syn.shift W) (orbitIndex (Syn.shift u) (Syn.shift i) (Syn.shift a) (var 0))
      (inst2 α (orbitIndex (Syn.shift u) (Syn.shift j) (Syn.shift a) (var 0)) (Syn.shift z)))
      (cell (Syn.shift W) (Syn.shift i) (inst2 α (Syn.shift j) (Syn.shift z))))

def orbitClosedPair (α : PTm 2) (W N u z i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ orbitClosedAt α (Syn.shift W) (Syn.shift N)
    (Syn.shift u) (Syn.shift z) (Syn.shift i) (Syn.shift j) (var 0))

def orbitClosedRow (α : PTm 2) (W N u z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ orbitClosedPair α (Syn.shift W) (Syn.shift N)
    (Syn.shift u) (Syn.shift z) (Syn.shift i) (var 0))

/-- Both indices move by the same two-sided translation before applying
the column numbering α. -/
def orbitClosed (α : PTm 2) (W N u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ orbitClosedRow α (Syn.shift W) (Syn.shift N)
    (Syn.shift u) (Syn.shift z) (var 0))

ipra_subst orbitClosedAt [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_cell,
  subst_orbitIndex,subst_inst2]
ipra_subst orbitClosedPair [Syn.subst_shift,Syn.shift_subst,subst_orbitClosedAt]
ipra_subst orbitClosedRow [Syn.subst_shift,Syn.shift_subst,subst_orbitClosedPair]
ipra_subst orbitClosed [Syn.subst_shift,Syn.shift_subst,subst_orbitClosedRow]

theorem orbitClosed_at (h : Γ ⊢[PRAAx] orbitClosed α W N u z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] rationalEq (cell W (orbitIndex u i a b) (inst2 α (orbitIndex u j a b) z))
      (cell W i (inst2 α j z)) := by
  ipra_elim h at i with [hi] using [orbitClosed,subst_orbitClosedRow]
    at j with [hj] using [orbitClosedRow,subst_orbitClosedPair]
    at a with [ha] using [orbitClosedPair,subst_orbitClosedAt]
    at b with [hb] using [orbitClosedAt,subst_rationalEq,subst_cell,subst_orbitIndex,subst_inst2]

private theorem restored {t : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (total q p d f)) (ht : Γ ⊢[PRAAx] lt t (total q p d f)) :
    let u := args q p d f
    let k := inst2 restoreIndex t (pairT a u)
    Γ ⊢[PRAAx] lt k (total q p d f) ⋏ inst2 (permutation true) a (pairT k u) ≐ t := by
  intro u k
  have h := permutes_relative hq hp ha
  exact .andI (range_at _ _ _ _ h.andE₂.andE₁ ht)
    ((relativeIndex_at k a u).eqSymm.eqTrans (inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₂ ht))

private theorem closed_column {k : PTm n} (h : Γ ⊢[PRAAx] orbitClosed α W N u z)
    (hj : Γ ⊢[PRAAx] lt j (N*N*N)) (hk : Γ ⊢[PRAAx] lt k N)
    (ha : Γ ⊢[PRAAx] lt (rem (quo j N) N) N) (hb : Γ ⊢[PRAAx] lt (rem j N) N)
    (eq : Γ ⊢[PRAAx] inst2 α (orbitIndex u k (rem (quo j N) N) (rem j N)) z ≐ quo (quo j N) N) :
    Γ ⊢[PRAAx] matEq (colVec (orbit W N N u) N j) (colVec W N (inst2 α k z)) N one := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hs] with [h,hj,hk,ha,hb,eq] using [subst_orbitClosed,subst_orbit,subst_colVec,
    subst_rationalEq,subst_cell,subst_inst2,subst_orbitIndex,quo,rem,subst_ap2]
  ipra_rw [le_antisymm (Common.le_of_lt_succ hs) (zero_le _)] using [subst_rationalEq,subst_cell]
  ipra_scope [i,s] sh Δ shifting [W,N,u,j,k,z]
  have e := orbitClosed_at h hi hk ha hb
  have col := (colVec_at (orbit W' N' N' u') N' j' i hi).eqTrans (orbit_at W' u' hi hj)
  exact rationalEq_congr ((cell_congr (.eqRefl _) (.eqRefl _) eq).eqTrans col.eqSymm)
    (colVec_at W' N' (inst2 α k' z') i hi).eqSymm e

private theorem annihilate_repeated_column {O R k : PTm n}
    (killed : Γ ⊢[PRAAx] matEq (matMul S W l N N) (zeroMat l N) l N)
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j R) (hk : Γ ⊢[PRAAx] lt k N)
    (same : Γ ⊢[PRAAx] matEq (colVec O N j) (colVec W N k) N one) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul S O l N R) i j) (cell (zeroMat l R) i j) := by
  have e := matEq_trans (matEq_symm (column_mul S O l N R j hj))
    (matEq_trans (matMul_congr_right S l N one same) (matEq_trans (column_mul S W l N N k hk)
      (colVec_congr_matEq killed hk)))
  exact rationalEq_congr (colVec_at _ _ _ _ hi)
    ((colVec_at _ _ _ _ hi).eqTrans ((zeroMat_at _ _ _ _ hi hk).eqTrans
      (zeroMat_at _ _ _ _ hi hj).eqSymm)) (matEq_at e hi (le_refl one))

theorem annihilate_orbit_of_orbitClosed
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (perm : Γ ⊢[PRAAx] permutes α τ (total q p d f) z)
    (closed : Γ ⊢[PRAAx] orbitClosed α W (total q p d f) (args q p d f) z)
    (killed : Γ ⊢[PRAAx] matEq (matMul S W l (total q p d f) (total q p d f))
      (zeroMat l (total q p d f)) l (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (matMul S (orbit W N N (args q p d f)) l N (N*N*N))
      (zeroMat l (N*N*N)) l (N*N*N) := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp,perm,closed,killed] using [subst_total,subst_args,subst_permutes,
    subst_orbitClosed,subst_orbit,subst_matEq,subst_matMul,subst_rationalEq,subst_cell,subst_zeroMat]
  ipra_scope [i,j] sh Δ shifting [q,p,d,f,z]
  let N := total q' p' d' f'
  let u := args q' p' d' f'
  let b := rem j N
  have pos := Common.pos_of_one_le (total_pos d' f' hq hp)
  have h := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have ht := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) h)
  have ha := (div_mod_at (x := quo j N) pos).andE₂
  have hb := (div_mod_at (x := j) pos).andE₂
  have rb := restored hq hp hb (range_at _ _ _ _ perm.andE₂.andE₁ ht)
  have ra := restored hq hp ha rb.andE₁
  have back := (congrInst2 (permutation true) (.eqRefl b)
    (Common.congrPairT ra.andE₂ (.eqRefl u))).eqTrans rb.andE₂
  have eq := (congrInst2 α back (.eqRefl z')).eqTrans (inverse_at _ _ _ _ _ perm.andE₂.andE₂.andE₂ ht)
  exact annihilate_repeated_column killed hi hj (range_at _ _ _ _ perm.andE₁ ra.andE₁)
    (closed_column closed hj ra.andE₁ ha hb eq)

theorem annihilate_ideal_of_orbitClosed
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (perm : Γ ⊢[PRAAx] permutes α τ (total q p d f) z)
    (closed : Γ ⊢[PRAAx] orbitClosed α W (total q p d f) (args q p d f) z)
    (killed : Γ ⊢[PRAAx] matEq (matMul S W l (total q p d f) (total q p d f))
      (zeroMat l (total q p d f)) l (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (matMul S (ideal W N N (args q p d f)) l N N) (zeroMat l N) l N :=
  annihilate (image _ _ (sym _) (pivots _))
    (annihilate_orbit_of_orbitClosed hq hp perm closed killed)

#print axioms orbitClosed_at
#print axioms annihilate_orbit_of_orbitClosed
#print axioms annihilate_ideal_of_orbitClosed

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
