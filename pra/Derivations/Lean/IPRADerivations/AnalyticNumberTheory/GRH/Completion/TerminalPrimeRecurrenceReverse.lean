import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceVectorAction

/-! Turn a walk relation with ascending rational coefficients into the companion column of a descending monic polynomial. The extra negation and multiplication by one normalize the rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (multiply negative)
open RationalAlgebra (negative_congr multiply_negative negative_involution)
open RationalGaussianEmbedding (embed embed_congr embed_recode embed_one scalarOne embed_canonical embed_multiply)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedMatrix (lift mul subst_lift)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending transition_entry
  fiber_orbit walk_orbit slice_same integral_ascending)
open TerminalLatticeKrylov (col col_at subst_col down down_at subst_down transition subst_transition
  reversed reverse_product col_product orbit)
open TerminalLatticeSpan (fiber)
open SpreadMatrixTrace (same row chain flip pre post)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_entry (C m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (transition (rows (ascending C m) m) m) i zero ≐ embed (entry C (slot m i)) := by
  refine (transition_entry _ _ _ hi).eqTrans
    ((embed_congr (negative_congr ((ascending_at C m i hi).eqTrans (multiply_negative _ _)))).eqTrans ?_)
  exact (embed_congr (negative_involution _)).eqTrans
    ((embed_recode _).eqTrans ((embed_multiply _ _).eqTrans
      ((qmul_congr embed_one (.eqRefl _)).eqTrans (one_mul_canonical _ (embed_canonical _)))))

theorem reverse_column (C m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (col (down (lift (rows C m) m) m) m zero)
      (col (transition (rows (ascending C m) m) m) m zero) m one := by
  unfold same row
  ipra_enter [hi,ht] with [hm] using [subst_col,subst_down,subst_lift,subst_rows,subst_transition,subst_ascending]
  ipra_scope [i,t] sh Δ shifting [C,m]
  have hs := slot_range _ _ hi
  have a := (entry_congr (row_at C' m' _ hs) (.eqRefl zero)).eqTrans (singleton_lookup _)
  exact (col_at _ _ _ _ _ hi ht).eqTrans ((down_at _ _ _ _ hi hm).eqTrans
    ((matrix_lookup _ _ _ _ _ hs hm).eqTrans ((embed_congr a).eqTrans
      ((reverse_entry _ _ _ hi).eqSymm.eqTrans (col_at _ _ _ _ _ hi ht).eqSymm))))

theorem reverse_sum (A B C m k : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] lt k m) :
    let b := col (lift B m) m k
    Γ ⊢[PRAAx] same (col (mul (lift (fiber A B m k) m) (lift (rows C m) m) m) m zero)
      (rightMap (reversed (lift A m) b m m)
        (col (transition (rows (ascending C m) m) m) m zero) m m one) m one := by
  intro b
  have h := post (lift (rows C m) m) m (fiber_orbit A B m k hk)
  exact chain (slice_same (chain h (reverse_product _ _ _ _)) hm)
    (chain (col_product _ _ _ _ _ _ hm) (pre _ _ (reverse_column _ _ hm)))

#print axioms reverse_entry
#print axioms reverse_column
#print axioms reverse_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
