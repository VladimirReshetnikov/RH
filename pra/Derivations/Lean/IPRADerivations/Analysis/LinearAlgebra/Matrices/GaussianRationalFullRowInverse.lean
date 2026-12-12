import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalOriginalSpanRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-!
# A computed right inverse from the coefficient row rank

For each coordinate unit vector, rewind the elimination of the
transposed coefficient table to obtain the actual column of the inverse.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalFullRowInverse

open_ipra exports
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at deltaSum sum_delta delta_body_at)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_shape transpose_lookup)
open GaussianRationalOriginalSpanRank (weights subst_weights original_witness)
open GaussianRationalRowSpan (combinationAt subst_columnData column_body_at combination_lookup membership
  membership_at)
open GaussianRationalRankNullityCriterion (rank)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightInverseRank (identityCells identityRow)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open GaussianRationalValueEquality (recode_equal_of_equal_values)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_length sequence_decode)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def unitBody : PTm 2 := delta (var 0) (var 1)

private def unitColumn (N j : PTm n) : PTm n := sequence unitBody N j

ipra_subst unitColumn [subst_sequence]

private theorem unit_at (N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (unitColumn N j) i ≐ delta i j := by
  simpa only [unitColumn,unitBody,inst2,subst_delta,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using sequence_decode unitBody hi (x := j)

private def inverseBody : PTm 3 :=
  entry (weights (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2)))
    (unitColumn (sndT (sndT (var 2))) (var 1))) (var 0)

/-- The (j)th column holds the actual coefficients of the (j)th unit vector. -/
def inverse (A N L : PTm n) : PTm n :=
  table inverseBody L N (pairT (transpose A N L) (pairT L N))

ipra_subst inverse [subst_table, subst_pairT, subst_transpose]

private theorem inverse_at (A N L k j : PTm n) (hk : Γ ⊢[PRAAx] lt k L)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (inverse A N L) k j ≐
      entry (weights (transpose A N L) L N (unitColumn N j)) k := by
  refine (table_lookup inverseBody L N (pairT (transpose A N L) (pairT L N)) k j hk hj).eqTrans ?_
  simp only [inverseBody,subst_entry,subst_weights,subst_unitColumn,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have hD := snd_pair (Γ := Γ) (transpose A N L) (pairT L N)
  ipra_congr (entry (weights (var 0) (var 1) (var 2) (unitColumn (var 2) (var 3))) (var 4) : PTm 5)
    with [fst_pair (transpose A N L) (pairT L N), (congrFst hD).eqTrans (fst_pair L N),
      (congrSnd hD).eqTrans (snd_pair L N), .eqRefl j, .eqRefl k]

private theorem dot_weights (A N L i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] scalarDot A (inverse A N L) L i j ≐
      combinationAt (transpose A N L) L (weights (transpose A N L) L N (unitColumn N j)) i := by
  unfold scalarDot combinationAt
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let N' := Syn.shift N
  let L' := Syn.shift L
  let i' := Syn.shift i
  let j' := Syn.shift j
  let C := weights (transpose A' N' L') L' N' (unitColumn N' j')
  simpa only [Δ,A',N',L',i',j',C,Syn.shift,subst_scalarData,subst_columnData,subst_transpose,
      subst_weights,subst_unitColumn,subst_inverse] using
    (scalar_body_at (Γ := Δ) A' (inverse A' N' L') i' j' (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) (inverse_at (Γ := Δ) A' N' L' (var 0) j' Prf.hyp0 (Order.shift_lt hj).wk)).eqTrans
        ((qmul_commutative _ _).eqTrans ((qmul_congr (.eqRefl _)
          (transpose_lookup (Γ := Δ) A' N' L' (var 0) i' Prf.hyp0 (Order.shift_lt hi).wk).eqSymm).eqTrans
          (column_body_at (Γ := Δ) (transpose A' N' L') C i' (var 0)).eqSymm)))

/-- The product with the replayed inverse has each indicated identity entry. -/
theorem inverse_cell (A N L i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose A N L) L N ≐ N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap A (inverse A N L) N L N) i j ≐ delta i j :=
  let T := transpose A N L
  let u := unitColumn N j
  let C := weights T L N u
  (right_map_cell A (inverse A N L) N L N i j hi hj).eqTrans
    ((dot_weights A N L i j hi hj).eqTrans
      ((recode_eq _ (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqSymm.eqTrans
        ((recode_congr (combination_lookup T L N C i hi).eqSymm).eqTrans
          ((recode_equal_of_equal_values _ _ (membership_at T L N C u i
            (original_witness T L N u (transpose_shape A N L) h (sequence_length unitBody N j)).andE₂.andE₂.andE₂ hi)).eqSymm.eqTrans
            ((recode_congr (unit_at N j i hi)).eqTrans (recode_eq _ (delta_canonical i j)))))))

theorem inverse_identity (A N L : PTm n) (h : Γ ⊢[PRAAx] rank (transpose A N L) L N ≐ N) :
    Γ ⊢[PRAAx] identityCells (rightMap A (inverse A N L) N L N) N := by
  unfold identityCells identityRow
  refine .allI (.impI (.allI (.impI ?_)))
  let A' := Syn.shift (Syn.shift A)
  let N' := Syn.shift (Syn.shift N)
  let L' := Syn.shift (Syn.shift L)
  let Δ := lt (var 0) N' :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] rank (transpose A' N' L') L' N' ≐ N' := by
    simpa only [Δ,A',N',L',Fm.shift,Fm.subst_eq,Syn.shift,subst_transpose,GaussianRationalRankNullityCriterion.subst_rank]
      using h.shift.wk.shift.wk
  simpa only [Δ,A',N',L',Syn.shift,GaussianTranslatedNonconstant.subst_recode,subst_cell,subst_rightMap,
    subst_inverse,subst_delta,Syn.subst_var,subst_lt] using
    (recode_congr (inverse_cell (Γ := Δ) A' N' L' (var (Fin.succ 0)) (var 0) hr
      (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N))).wk Prf.hyp0)).eqTrans
      (recode_eq _ (delta_canonical (var (Fin.succ 0)) (var 0)))

private theorem swap_delta (r j : PTm n) : Γ ⊢[PRAAx] delta r j ≐ delta j r :=
  .orE (eq_or_ne r j) ((delta_equal _ _ Prf.hyp0).eqTrans (delta_equal _ _ Prf.hyp0.eqSymm).eqSymm)
    ((delta_unequal _ _ Prf.hyp0).eqTrans (delta_unequal _ _ (.impI (.impE Prf.hyp1 Prf.hyp0.eqSymm))).eqSymm)

private def rowReader : PTm 2 := entry (var 1) (var 0)

private theorem row_reader_at (F i j : PTm n) :
    inst2 rowReader j (entry F i) = cell F i j := by
  simp only [rowReader,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,cell]

/-- Right multiplication by the basis coefficients and their computed inverse
recovers the original row, with its scalar codes normalized. -/
theorem multiply_inverse_right_at (F B b N L i j : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose B N L) L N ≐ N)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap (rightMap F B b N L) (inverse B N L) b L N) i j ≐ recode (cell F i j) := by
  let U := inverse B N L
  let I := rightMap B U N L N
  exact (right_map_assoc_at F B U b N L N i j hi hj).eqTrans
    ((right_map_cell F I b N N i j hi hj).eqTrans
      ((show Γ ⊢[PRAAx] scalarDot F I N i j ≐ deltaSum rowReader N j (entry F i) from by
        unfold scalarDot deltaSum
        refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
        ipra_enter [hin] with [hs := h] using [Fm.subst_eq, subst_transpose,
          GaussianRationalRankNullityCriterion.subst_rank]
        let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
        let F' := Syn.shift F
        let B' := Syn.shift B
        let N' := Syn.shift N
        let L' := Syn.shift L
        let i' := Syn.shift i
        let j' := Syn.shift j
        let I' := rightMap B' (inverse B' N' L') N' L' N'
        have d := delta_body_at (Γ := Δ) rowReader j' (var 0) (entry F' i')
        rw [row_reader_at] at d
        simpa only [Δ,F',B',N',L',i',j',I',I,U,Syn.shift,subst_scalarData,subst_rightMap,subst_inverse,
          subst_pairT,subst_entry,row_reader_at] using
          (scalar_body_at (Γ := Δ) F' I' i' j' (var 0)).eqTrans
            ((qmul_congr (.eqRefl _) ((inverse_cell (Γ := Δ) B' N' L' (var 0) j' hs Prf.hyp0 (Order.shift_lt hj).wk).eqTrans (swap_delta _ _))).eqTrans
              ((qmul_commutative _ _).eqTrans d.eqSymm))).eqTrans
        (by simpa only [row_reader_at] using GaussianRationalMatrixFiniteSums.sum_delta rowReader N j (entry F i) hj)))

theorem inverse_identity_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (rank (transpose (var 0) (var 1) (var 2)) (var 2) (var 1) ≐ var 1 ⟶
      identityCells (rightMap (var 0) (inverse (var 0) (var 1) (var 2)) (var 1) (var 2) (var 1)) (var 1)) :=
  closeUniv 3 (.impI (inverse_identity _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianRationalFullRowInverse
