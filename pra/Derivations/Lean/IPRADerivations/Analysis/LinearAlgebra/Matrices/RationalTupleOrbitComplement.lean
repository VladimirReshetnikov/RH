import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleOrbitRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeedMotion

/-! # Stable orthogonal complement of the translated family

Changing row i to a⁻¹ i b sends the column indices (x,y) to
(a⁻¹ x,b⁻¹ y). Both changes are permutations, so the projector and
its complement are stable under two-sided tuple translations. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total total_pos args subst_args permutation permutation_at permutes_ranks
   motion motionAt motionArgs motion_at motion_lt subst_motion subst_motionArgs permutes_motion
   move_lt move_congr undo_move)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalIdempotentBasis (rank trace)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (complement complement_count commutes_selected)
open RationalMatrixAlgebra (identityMat cell_congr)
open RationalPermutationMatrix (invariantRect invariantRectRow invariant_of_commutes
  invariant_at intertwines transpose_intertwines)
open RationalPermutationSum (cartesian cartesianData subst_cartesianData cartesian_at cartesian_permutes)
open RationalTensorPower (span_projector stable stableColumns stableRow stablePair stableAt stable_id stable_sub)
open private reverse_perm from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIntertwining

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i j a b : PTm n}

private theorem moved_entry (c : PTm 2) (z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f))
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f*total p d f)) :
    let m := total p d f
    let u := args p d f
    let q := permutation true
    let O := tupleOrbit c p d f z
    Γ ⊢[PRAAx] cell O (inst2 motionAt i (motionArgs p d f a b))
      (inst2 (cartesian q q) j (cartesianData m (pairT a u) (pairT b u))) ≐ cell O i j := by
  intro m u q O
  have t := Common.pos_of_one_le (total_pos d f hp)
  have hx := Division.quo_lt_of_lt_mul t hj
  have hy := (div_mod_at (x := j) t).andE₂
  have hx' := move_lt true hp ha hx
  have hy' := move_lt true hp hb hy
  have col := (cartesian_at (Γ := Γ) q q j m (pairT a u) (pairT b u)).eqTrans
    (congrAdd (congrMul (permutation_at true p d f a _) (.eqRefl _)) (permutation_at true p d f b _))
  refine (cell_congr (.eqRefl O) (motion_at _ _ _ _ _ _) col).eqTrans ?_
  refine (tupleOrbit_packed c z hp (motion_lt hp hi ha hb) hx' hy').eqTrans ?_
  have e := (orbit_motion_product hp hi ha hb hx' hy').eqTrans
    (move_congr true p d f (move_congr true p d f (.eqRefl i) (undo_move true hp ha hx))
      (undo_move true hp hb hy))
  exact (congrInst2 c e (.eqRefl _)).eqTrans (tupleOrbit_at c z hp hi hj).eqSymm

theorem tupleOrbit_motion (c : PTm 2) (z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    let m := total p d f
    let u := args p d f
    let q := permutation true
    Γ ⊢[PRAAx] invariantRect motionAt (cartesian q q) (tupleOrbit c p d f z) m (m*m)
      (motionArgs p d f a b) (cartesianData m (pairT a u) (pairT b u)) := by
  dsimp only [invariantRect,invariantRectRow]
  ipra_enter [hi,hj] with [hp,ha,hb] using [subst_rationalEq,subst_cell,subst_inst2,
    subst_tupleOrbit,subst_motionArgs,subst_cartesianData,subst_total,subst_args]
  exact rationalEq_of_eq (moved_entry c _ hp ha hb hi hj)

private theorem orbitPart_motion (c : PTm 2) (z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f))
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f)) :
    let E := orbitPart c p d f z
    Γ ⊢[PRAAx] rationalEq (cell E (motion p d f i a b) (motion p d f j a b)) (cell E i j) := by
  have l := permutes_motion hp ha hb
  have r := cartesian_permutes (total_pos d f hp)
    (reverse_perm (permutes_ranks hp ha)) (reverse_perm (permutes_ranks hp hb))
  have k := tupleOrbit_motion c z hp ha hb
  have inv := invariant_of_commutes l (commutes_selected (intertwines l r k) (transpose_intertwines l r k))
  have e := invariant_at inv hi hj
  ipra_rw* [motion_at] at e using [subst_cell,subst_rationalEq]
  exact e

theorem stable_orbitPart (c : PTm 2) (d f z : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] stable (orbitPart c p d f z) p d f := by
  simp only [stable,stableColumns,stableRow,stablePair,stableAt,SumTactics.inst2_var0]
  ipra_enter [hi,hj,ha,hb] with [hp] using [subst_orbitPart,subst_total,subst_motion,subst_cell,
    subst_rationalEq,subst_inst2]
  exact orbitPart_motion c _ hp ha hb hi hj

theorem stable_orbit_complement (c : PTm 2) (d f z : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] stable (complement (orbitPart c p d f z) (total p d f)) p d f :=
  stable_sub hp (stable_id hp d f) (stable_orbitPart c d f z hp)

theorem orbit_complement_rank {c H N : PTm 2} {z r s u v : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (right : Γ ⊢[PRAAx] orbitFixes false c H p d f z r u)
    (normal : Γ ⊢[PRAAx] orbitFixes true c N p d f z s v) :
    let m := total p d f
    let A := complement (orbitPart c p d f z) m
    Γ ⊢[PRAAx] le (m*(r*s)) (rank A m*(r*s)+m*m) := by
  intro m A
  have h := (span_projector (Γ := Γ) (tupleOrbit c p d f z) m (m*m)).andE₁
  have eq := complement_count (identityMat m) _ m _ (sym m) (pivots m) h (trace h)
  have loss := orbitPart_rank_le hp right normal
  exact le_congr ((add_mul _ _ (r*s)).eqSymm.eqTrans (congrMul eq (.eqRefl _))) (.eqRefl _)
    (add_le_add_left (rank A m*(r*s)) loss)

#print axioms tupleOrbit_motion
#print axioms stable_orbitPart
#print axioms stable_orbit_complement
#print axioms orbit_complement_rank

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
