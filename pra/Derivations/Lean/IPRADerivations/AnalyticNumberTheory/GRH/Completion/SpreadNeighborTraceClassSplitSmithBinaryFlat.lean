import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryRow

/-! Lift a vanished imaginary row to two divisible rows of the full rational matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}

open LeanProofs.IPRA.Foundations.FiniteSetExponential (fst_lt snd_lt)
open GaussianRationalHorner (qmul_canonical)

def flat (H u i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift u) ⟶ cell (Syn.shift H) (Syn.shift i) (var 0) ≐ qzero)
ipra_subst flat [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_qzero]

theorem flat_at (h : Γ ⊢[PRAAx] flat H u i) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell H i j ≐ qzero := by
  ipra_elim h at j with [hj] using [flat,subst_cell,subst_qzero]

theorem pair_at (g : Γ ⊢[PRAAx] integralRow G u i Z) (f : Γ ⊢[PRAAx] flat H u i)
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two) (hi : Γ ⊢[PRAAx] lt i u)
    (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] isIntCell (qmul Z (cell (codedRealify G H u) (u*a+i) (u*b+j))) := by
  have r := flat_lt ha hi
  have c := flat_lt hb hj
  have v := isKron_read (kron_isKron (Γ := Γ) (matId two) G two two u u) ha hi hb hj
  have w := isKron_read (kron_isKron (Γ := Γ) omegaBlock H two two u u) ha hi hb hj
  have y := w.eqTrans ((qmul_congr (.eqRefl _) (flat_at f hj)).eqTrans (qmul_zero_right _))
  refine isIntCell_congr ?_ (isIntCell_qmul (integerCells_at (id_integer two) ha hb) (row_at g hj))
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl Z)
    ((matAdd_at _ _ _ _ _ _ r c).eqTrans (qadd_congr v y))).eqSymm
  ipra_gauss_eq

theorem pair_row (g : Γ ⊢[PRAAx] integralRow G u i Z) (f : Γ ⊢[PRAAx] flat H u i)
    (ha : Γ ⊢[PRAAx] lt a two) (hi : Γ ⊢[PRAAx] lt i u) :
    Γ ⊢[PRAAx] integralRow (codedRealify G H u) (two*u) (u*a+i) Z := by
  unfold integralRow
  ipra_enter [hj] with [g,f,ha,hi] using [subst_integralRow,subst_flat,subst_isIntCell,
    subst_cell,subst_qmul,subst_codedRealify]
  have e := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have z := pair_at g f ha (fst_lt e hj) hi (snd_lt e (var 0))
  ipra_rw [← (div_mod_at (x := var 0) e).andE₁] at z using [subst_isIntCell,subst_cell,subst_qmul]
  exact z

#print axioms flat_at
#print axioms pair_at
#print axioms pair_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
