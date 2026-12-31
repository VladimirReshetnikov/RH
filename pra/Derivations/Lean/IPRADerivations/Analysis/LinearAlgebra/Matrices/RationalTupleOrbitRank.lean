import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFreeColumnRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleOrbitPositions

/-! # Rank of the two-sided translates of a tuple function

For m tuple ranks, r distinct right periods and s distinct conjugations
preserving the function, each column has at least r s distinct copies
among the m² columns. The same upper bound holds for the projector onto
their span. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple (total subst_total total_pos)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto boundedInjective)
open private distinctRow from IPRADerivations.Foundations.BoundedInverse
open RationalIdempotentBasis (rank)
open RationalIndependentColumns (selectedRank freeColumns copiesAt subst_copiesAt)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec subst_colVec)
open RationalTensorPower (span subst_span span_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f z r s u v j k : PTm n} {c H N : PTm 2}

def orbitPart (c : PTm 2) (p d f z : PTm n) :=
  let m := total p d f
  span (tupleOrbit c p d f z) m (m*m)

ipra_subst orbitPart [subst_span,subst_total,subst_tupleOrbit]

variable (hp : Γ ⊢[PRAAx] le two p)
    (right : Γ ⊢[PRAAx] orbitFixes false c H p d f z r u)
    (normal : Γ ⊢[PRAAx] orbitFixes true c N p d f z s v)

include hp right normal

theorem orbitPositions_column (hj : Γ ⊢[PRAAx] lt j (total p d f*total p d f))
    (hk : Γ ⊢[PRAAx] lt k (r*s)) :
    let m := total p d f
    let O := tupleOrbit c p d f z
    let a := inst2 (orbitPositions H N) k (pairT j (shiftData p d f s u v))
    Γ ⊢[PRAAx] matEq (colVec O m j) (colVec O m a) m one := by
  dsimp only
  have m := Common.pos_of_one_le (total_pos d f hp)
  have t := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hk))
  have q := Division.quo_lt_of_lt_mul t (lt_congr (.eqRefl _) (mul_comm _ _) hk)
  have a := div_mod_at (x := j) m
  have eq := a.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have col := orbit_shift_column hp right normal (Division.quo_lt_of_lt_mul m hj) a.andE₂ q
    (div_mod_at (x := k) t).andE₂
  dsimp only at col
  ipra_rw [eq.eqSymm] at col using [subst_matEq,subst_colVec]
  ipra_rw [orbitPositions_at] using [subst_matEq,subst_colVec]
  exact col

theorem tupleOrbit_copies (hj : Γ ⊢[PRAAx] lt j (total p d f*total p d f)) :
    let m := total p d f
    Γ ⊢[PRAAx] copiesAt (orbitPositions H N) (tupleOrbit c p d f z)
      m (m*m) (r*s) (shiftData p d f s u v) j := by
  dsimp only [copiesAt]
  refine .andI ?_ (.andI ?_ ?_)
  · unfold boundedInto
    ipra_enter [hk] with [hp,right,normal,hj] using [subst_orbitFixes,subst_total,subst_inst2,subst_shiftData]
    exact orbitPositions_lt hp right normal hj hk
  · unfold boundedInjective distinctRow
    ipra_enter [hk,hl,e] with [hp,right,normal,hj] using [subst_orbitFixes,subst_total,subst_inst2,subst_shiftData]
    exact orbitPositions_injective hp right normal hj hk hl e
  · ipra_enter [hk] with [hp,right,normal,hj] using [subst_orbitFixes,subst_total,subst_inst2,
      subst_shiftData,subst_matEq,subst_colVec,subst_tupleOrbit]
    exact orbitPositions_column hp right normal hj hk

theorem tupleOrbit_free :
    let m := total p d f
    Γ ⊢[PRAAx] freeColumns (orbitPositions H N) (tupleOrbit c p d f z)
      m (m*m) (r*s) (shiftData p d f s u v) := by
  dsimp only [freeColumns]
  ipra_enter [hj] with [hp,right,normal] using [subst_orbitFixes,subst_total,subst_copiesAt,
    subst_tupleOrbit,subst_shiftData]
  exact tupleOrbit_copies hp right normal hj

theorem tupleOrbit_rank_le :
    let m := total p d f
    Γ ⊢[PRAAx] le (selectedRank (identityMat m) (tupleOrbit c p d f z) m (m*m)*(r*s)) (m*m) :=
  freeColumns.rank_le (tupleOrbit_free hp right normal)

theorem orbitPart_rank_le :
    let m := total p d f
    Γ ⊢[PRAAx] le (rank (orbitPart c p d f z) m*(r*s)) (m*m) :=
  le_congr (congrMul (span_rank _ _ _).eqSymm (.eqRefl _)) (.eqRefl _)
    (tupleOrbit_rank_le hp right normal)

#print axioms orbitPositions_column
#print axioms tupleOrbit_copies
#print axioms tupleOrbit_free
#print axioms tupleOrbit_rank_le
#print axioms orbitPart_rank_le

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
