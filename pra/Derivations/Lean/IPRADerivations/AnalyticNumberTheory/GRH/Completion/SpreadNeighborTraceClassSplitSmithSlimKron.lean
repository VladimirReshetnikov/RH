import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimTensor

/-! An integral basis with small absolute column sums retains the
multiplicative bound when tensored with another such basis. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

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
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open LeanProofs.IPRA.Foundations.SumFlatten (flB)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (fst_lt snd_lt)

theorem weight_kron (a : Γ ⊢[PRAAx] integerCells A m) (b : Γ ⊢[PRAAx] integerCells B u)
    (h : Γ ⊢[PRAAx] lt j (m*u)) :
    Γ ⊢[PRAAx] weight (kron A B m m u u) (m*u) j ≐
      weight A m (quo j u) * weight B u (rem j u) := by
  have e := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) h))
  refine Prf.eqTrans ?_ (flat_terms m (pairT A (quo j u)) (pairT B (rem j u)) e)
  unfold weight
  apply sum_congr_bounded
  ipra_enter [hi] with [a,b,h,e] using [subst_integerCells,subst_inst2,quo,rem]
  have x := integerCells_at a (fst_lt e hi) (fst_lt e h)
  have y := integerCells_at b (snd_lt e (var 0)) (snd_lt e (Syn.shift j))
  exact (col_at _ _ _).eqTrans ((size_congr (isKron_at (kron_isKron _ _ _ _ _ _) hi h)).eqTrans
    ((size_mul x y).eqTrans (flat_at _ _ _ _ _ _).eqSymm))

def light (A N r : PTm n) :=
  integerCells A N ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (weight (Syn.shift A) (Syn.shift N) (var 0)) (Syn.shift r))

ipra_subst light [Syn.subst_shift,Syn.shift_subst,subst_integerCells,subst_weight]

theorem light_at (h : Γ ⊢[PRAAx] light A N r) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (weight A N j) r := by
  have x := h.andE₂
  ipra_elim x at j with [hj] using [subst_weight]

theorem light_kron (a : Γ ⊢[PRAAx] light A m c) (b : Γ ⊢[PRAAx] light B u d) :
    Γ ⊢[PRAAx] light (kron A B m m u u) (m*u) (c*d) := by
  refine .andI (integerCells_of_isKron (kron_isKron _ _ _ _ _ _) a.andE₁ b.andE₁) ?_
  ipra_enter [h] with [a,b] using [subst_light,subst_weight,subst_kron]
  have e := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) h))
  exact le_congr (weight_kron a.andE₁ b.andE₁ h).eqSymm (.eqRefl _)
    (le_trans (mul_le_mul_right _ (light_at a (fst_lt e h))) (mul_le_mul_left _ (light_at b (snd_lt e _))))

#print axioms weight_kron
#print axioms light_at
#print axioms light_kron

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
