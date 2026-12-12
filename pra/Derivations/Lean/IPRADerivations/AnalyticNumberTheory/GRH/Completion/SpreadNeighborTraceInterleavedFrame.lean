import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceInterleavedCopies

/-! The repeated Gram test now reads a single basis product
whenever the vector indices agree, and zero otherwise. A
bound on the one-summand dual diagonal works unchanged
for every multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Interleaved

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminantLastRowProduct (cell_congr)
open SpreadOrthogonalProjector (gram subst_gram adjoint subst_adjoint adjoint_at)
open SpreadNeighborRepeatedColumns (copies subst_copies)
open SpreadNeighborRepeatedTrace (tile subst_tile tiles subst_tiles)
open SpreadNeighborGramFrame (frame diagonal)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalFiberVandermonde (subst_delta)
open GaussianTranslatedNonconstant (recode_congr subst_recode)
open GaussianPositiveRealArithmetic (positive_congr)
open SpreadNeighborGramGap (sub_congr)
open SpreadNeighborGramFrame (subst_diagonal at_index)

def entry (C m i j : PTm n) :=
  sel (eqb (rem i m) (rem j m)) (cell C (quo i m) (quo j m)) qzero

ipra_subst entry [sel,subst_cell,subst_qzero]

variable {f m i j C H U b R : PTm n}

theorem primal_at (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] same C (gram H b f) f f)
    (hi : Γ ⊢[PRAAx] lt i (f*m)) (hj : Γ ⊢[PRAAx] lt j (f*m)) :
    Γ ⊢[PRAAx] cell (gram (columns H b f m) (b*m) (f*m)) i j ≐ entry C m i j := by
  have a := inside hm hi
  have d := inside hm hj
  have e := SpreadMatrixTrace.read (SpreadNeighborRepeatedColumns.primal m hf h) a d
  refine (pairing _ _ _ hm hi hj).eqTrans (e.eqSymm.eqTrans
    ((SpreadNeighborRepeatedTrace.read _ _ a d).eqTrans ?_))
  unfold tile entry
  ipra_rw [(index hm hi).andE₁,(index hm hj).andE₁,(index hm hi).andE₂,(index hm hj).andE₂]
    using [sel,subst_cell]

theorem dual (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] identityCells (rightMap (adjoint U b f) H f b f) f) :
    Γ ⊢[PRAAx] identityCells (rightMap (adjoint (columns U b f m) (b*m) (f*m))
      (columns H b f m) (f*m) (b*m) (f*m)) (f*m) := by
  have e := SpreadNeighborRepeatedColumns.dual m hf h
  ipra_enter [hi,hj] with [e,hm] using [subst_identityCells,subst_rightMap,subst_adjoint,
    subst_columns,subst_copies,subst_recode,subst_delta,subst_cell]
  exact (recode_congr (pairing _ _ _ hm hi hj)).eqTrans
    ((SpreadInducedAction.identity_at _ _ _ _ e (inside hm hi) (inside hm hj)).eqTrans (unit hm hi hj))

private theorem self (U b f : PTm n) :
    Γ ⊢[PRAAx] same (gram U b f) (gram U b f) f f := by
  ipra_enter [_hi,_hj] using [subst_gram,subst_cell]
  exact .eqRefl _

theorem diagonal_at (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] diagonal (gram U b f) f R) :
    Γ ⊢[PRAAx] diagonal (gram (columns U b f m) (b*m) (f*m)) (f*m) R := by
  ipra_enter [hi] with [hm,hf,h] using [subst_diagonal,subst_gram,subst_columns,subst_cell,
    GaussianPositiveRealArithmetic.subst_positive,GaussianRationalMetric.subst_qsub,
    GaussianRationalNaturalScale.subst_naturalPoint]
  have e := primal_at hm hf (self (Syn.shift U) (Syn.shift b) _) hi hi
  unfold entry at e
  exact positive_congr (sub_congr (.eqRefl _) (e.eqTrans (sel_one (eqb_of_eq (.eqRefl _)))).eqSymm)
    (at_index h (quotient hm hi))

#print axioms dual
#print axioms diagonal_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Interleaved
