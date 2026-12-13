import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryMatrix

/-! A transition congruent to the identity modulo three fixes every
member of a finite integral matrix family which it preserves. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero
variable {M T : PTm 2} {x L : PTm n}

theorem matrix_flow (d : Γ ⊢[PRAAx] integerCells D N) (h : Γ ⊢[PRAAx] moves M T x L N D)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] flow (matrixObs M) (advance T) (args x D N a b) L := by
  unfold flow level
  ipra_enter [hi] with [d,h,ha,hb] using [subst_integerCells,subst_moves,subst_rule,subst_args,subst_inst2]
  have r := lookup h hi
  have y := lookup h r.andE₁
  refine .andI (lt_congr (advance_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) r.andE₁) ?_
  exact stage_rule d r.andE₂.andE₁ y.andE₂.andE₁ r.andE₂.andE₂ ha hb
    (observed_next M T _ _ _ _ _ (var 1) _) (matrixObs_at M _ _ _ _ _ _ _)
    (matrixObs_at M _ _ _ _ _ _ _)

theorem first_eq {G : PTm 3} (h : Γ ⊢[PRAAx] flow G T x L)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] ZT.eq (obs G x zero (inst2 T i x)) (obs G x zero i) := by
  have u := (act h zero hi).andE₂
  unfold rule at u
  have e := ZT.toZ_eq u
  have z : ZT.toZ Γ (obs G x (succ zero) i) = 0 := int_zero (constant h hi)
  rw [ZT.toZ_add,ZT.toZ_mul,z] at e
  exact ZT.derive (e.trans (by ring))

theorem fixed_at (d : Γ ⊢[PRAAx] integerCells D N) (h : Γ ⊢[PRAAx] moves M T x L N D)
    (hi : Γ ⊢[PRAAx] lt i L) (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] cell (inst2 M (inst2 T i x) x) a b ≐ cell (inst2 M i x) a b := by
  have e := first_eq (matrix_flow d h ha hb) hi
  have u := observed_next (Γ := Γ) M T x D N a b zero i
  have v := matrixObs_at (Γ := Γ) M x D N a b zero i
  have X := (lookup h hi).andE₂.andE₁
  have Y := (lookup h (lookup h hi).andE₁).andE₂.andE₁
  have f := read_eq (stage_int d Y ha hb u) (stage_int d X ha hb v) e
  exact (u.eqTrans (read (start_stage D Y) ha hb)).eqSymm.eqTrans
    (f.eqTrans (v.eqTrans (read (start_stage D X) ha hb)))

theorem fixed (d : Γ ⊢[PRAAx] integerCells D N) (h : Γ ⊢[PRAAx] moves M T x L N D)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] same (inst2 M (inst2 T i x) x) (inst2 M i x) N N := by
  unfold same row
  ipra_enter [ha,hb] with [d,h,hi] using [subst_integerCells,subst_moves,subst_inst2,subst_cell]
  exact fixed_at d h hi ha hb

#print axioms matrix_flow
#print axioms first_eq
#print axioms fixed_at
#print axioms fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
