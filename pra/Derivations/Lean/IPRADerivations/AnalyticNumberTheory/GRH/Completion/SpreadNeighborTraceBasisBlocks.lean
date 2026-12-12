import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisTerms

/-! The leading block of the observed form consists of
interleaved copies of the trace pairing. These cell identities
also hold when further lattice coordinates are present. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr_parts subst_signed)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSeries.Family.Regular (Structure forms count subst_count)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborPartMatrix (table subst_table)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborSeries.Family.Regular (constant subst_constant)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborSeries.Family.Regular (count_pos)

def initial (F : PTm 1) (z : PTm n) := inst1 F z*count (inst1 F z)
ipra_subst initial [subst_inst1,subst_count]

variable {F D : PTm 1} {i j z : PTm n}

theorem same_block (A : Structure) (w : PTm 2) (D : PTm 1)
    (h : Γ ⊢[PRAAx] le (initial F z) (inst1 D z))
    (hi : Γ ⊢[PRAAx] lt i (initial F z)) (hj : Γ ⊢[PRAAx] lt j (initial F z))
    (e : Γ ⊢[PRAAx] rem i (count (inst1 F z)) ≐ rem j (count (inst1 F z))) :
    let f := inst1 F z
    let m := count f
    Γ ⊢[PRAAx] cell (positiveRow A w D F z) i j ≐ cell (matrixAt A w f z) (quo i m) (quo j m) := by
  dsimp only
  have hm := count_pos (Γ := Γ) (inst1 F z)
  refine (row_at _ _ _ _ _ _ _ (le_trans hi h) (le_trans hj h)).eqTrans
    (Prf.eqTrans ?_ (cell_at _ _ _ _ _ _ (Interleaved.quotient hm hi) (Interleaved.quotient hm hj)).eqSymm)
  unfold pairing
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hl] with [h,hi,hj,e,hm] using [subst_initial,subst_pos,subst_inst1,subst_count]
  exact (term_at _ _ _ _ _ _ _ _ (le_trans hi h) (le_trans hj h) hl).eqTrans
    ((qmul_congr (.eqRefl _) (shared _ _ _ hm hi hj e)).eqTrans (body_at _ _ _ _ _ _).eqSymm)

theorem distinct_blocks (A : Structure) (w : PTm 2) (D : PTm 1)
    (h : Γ ⊢[PRAAx] le (initial F z) (inst1 D z))
    (hi : Γ ⊢[PRAAx] lt i (initial F z)) (hj : Γ ⊢[PRAAx] lt j (initial F z))
    (e : Γ ⊢[PRAAx] neg (rem i (count (inst1 F z)) ≐ rem j (count (inst1 F z)))) :
    Γ ⊢[PRAAx] cell (positiveRow A w D F z) i j ≐ qzero := by
  refine (row_at _ _ _ _ _ _ _ (le_trans hi h) (le_trans hj h)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_)
  ipra_enter [hl] with [h,hi,hj,e] using [subst_initial,subst_pos,subst_inst1,subst_count,subst_qzero]
  exact (term_at _ _ _ _ _ _ _ _ (le_trans hi h) (le_trans hj h) hl).eqTrans
    ((qmul_congr (.eqRefl _) (separated _ _ _ hi hj e)).eqTrans (qmul_zero_right _))

theorem at_block (A : Structure) (w : PTm 2) (D : PTm 1)
    (h : Γ ⊢[PRAAx] le (initial F z) (inst1 D z))
    (hi : Γ ⊢[PRAAx] lt i (initial F z)) (hj : Γ ⊢[PRAAx] lt j (initial F z)) :
    let f := inst1 F z
    Γ ⊢[PRAAx] cell (positiveRow A w D F z) i j ≐
      Interleaved.entry (matrixAt A w f z) (count f) i j := by
  dsimp only
  unfold Interleaved.entry
  ipra_rcases eq_or_ne (rem i (count (inst1 F z))) (rem j (count (inst1 F z))) as e | e with [h,hi,hj]
  · exact (same_block A w D h hi hj e).eqTrans (sel_one (eqb_of_eq e)).eqSymm
  · exact (distinct_blocks A w D h hi hj e).eqTrans (sel_zero (eqb_of_ne e)).eqSymm

#print axioms at_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
