import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPrimePowers

/-! At exponent coordinates (a,i),(b,j), the generated rank-one
reference table is the binary trace entry times the prime-power
product. The factor count and the width are independent terms. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborKronecker (leading tensor read_pair inner)
open SpreadNeighborOrdinaryBlock (blockValue)
open SpreadNeighborCoefficientCount (block_cell)
open SpreadNeighborRepeatedColumns (offset_lt)

variable (P E : PTm 2)

def lattice (Y : Family) (length : PTm 1) :=
  tensor Y (form (program (baseInput P) (scaleInput P E) length Y.places))

theorem tensor_entry (Y : Family) (length : PTm 1) (x : PTm n)
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (hi : Γ ⊢[PRAAx] lt i (inst1 Y.places x)) (hj : Γ ⊢[PRAAx] lt j (inst1 Y.places x)) :
    let f := inst1 Y.places x
    Γ ⊢[PRAAx] cell (inst2 (lattice P E Y length).reference zero x) (f*a+i) (f*b+j) ≐
      qmul (signed (blockValue a b) zero) (ramanujan P E (inst1 length x) x i j) := by
  intro f
  have d := div_mod_unique_at (q := b) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj))
    (.eqRefl _) hj
  unfold lattice
  ipra_rw [leading Y _ x] using [subst_cell]
  refine (read_pair _ _ ha hi (offset_lt hj hb)).eqTrans ?_
  ipra_rw [d.andE₁,d.andE₂] using [subst_cell,subst_qmul]
  exact qmul_congr (block_cell _ _ ha hb) (matrix_at _ _ _ _ _ hi hj)

#print axioms tensor_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
