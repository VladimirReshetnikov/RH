import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimBudget

/-! A matrix supported on column zero reads just row zero in any product. -/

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

open GaussianRationalMatrixFiniteSums (sum_delta_canonical delta_body_at scalar_body_at subst_scalarData scalarBody scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalHorner (qmul_canonical canonical_congr)

def only (A u i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift u) ⟶ lt zero (var 0) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐ qzero)
ipra_subst only [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_qzero]

def single (A u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift u) ⟶ only (Syn.shift A) (Syn.shift u) (var 0))
ipra_subst single [Syn.subst_shift,Syn.shift_subst,subst_only]

theorem off (h : Γ ⊢[PRAAx] single A u) (hi : Γ ⊢[PRAAx] lt i u)
    (hj : Γ ⊢[PRAAx] lt j u) (p : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] cell A i j ≐ qzero := by
  ipra_specialize h at i as d with [hi] using [single,subst_only]
  ipra_elim d at j with [hj,p] using [only,subst_cell,subst_qzero]

theorem single_mul (h : Γ ⊢[PRAAx] single A u) (hu : Γ ⊢[PRAAx] lt zero u)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell (rightMap A B u u u) i j ≐ qmul (cell A i zero) (cell B zero j) := by
  let x := scalarData A B i j
  have e := scalar_body_at (Γ := Γ) A B i j zero
  have d := sum_delta_canonical scalarBody u zero x hu (canonical_congr e (qmul_canonical _ _))
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (d.eqTrans e))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,hi] using [x,subst_scalarData,subst_inst2,subst_single]
  refine Prf.eqTrans ?_ (delta_body_at scalarBody _ _ _).eqSymm
  ipra_cases (lt_or_le zero (var 0)) as [a,b] with [hk,h,hi]
  · have z := (scalar_body_at _ (Syn.shift B) _ (Syn.shift j) _).eqTrans
      ((qmul_congr (off h hi hk a) (.eqRefl _)).eqTrans (qmul_zero_left _))
    exact z.eqTrans ((qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _)).eqSymm
  · ipra_rw [le_antisymm b (zero_le _),delta_equal _ _ (.eqRefl _),scalar_body_at] using [subst_delta,subst_inst2,subst_qmul]
    exact ((qmul_commutative _ _).eqTrans (qmul_one_right _ (qmul_canonical _ _))).eqSymm

theorem single_pre (G : PTm n) (h : Γ ⊢[PRAAx] single A u) :
    Γ ⊢[PRAAx] single (rightMap G A u u u) u := by
  unfold single only
  ipra_enter [hi,hj,hp] with [h] using [subst_single,subst_rightMap,subst_cell,subst_qzero]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  apply GaussianRationalMatrixFiniteSums.sum_zero_of_terms
  ipra_enter [hk] with [h,hj,hp] using [subst_single,subst_scalarData,subst_inst2,subst_qzero]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (off h hk hj hp)).eqTrans (qmul_zero_right _))

#print axioms single_pre
#print axioms off
#print axioms single_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
