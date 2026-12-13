import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryArea

/-! A label collision cannot occur in the same row. -/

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

open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (ad ad_cases congr_sq rem_cancel le_of_diff eq_of_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2 shift_pos)
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

theorem vertical (t : PTm n) (hm : Γ ⊢[PRAAx] lt (num 9239) m) :
    Γ ⊢[PRAAx] le one (vert m t) := by
  have h := le_trans (Common.one_le_succ _) hm
  have b := Common.pos_of_one_le h
  have w := Common.le_of_sq_le (le_trans (span_sq h)
    (mul_le_mul_right m (show Γ ⊢[PRAAx] le (num 400) m by ipra_le! with [hm])))
  have z := collision t b
  ipra_cases (zero_or_succ (vert m t)) as [v,u] with [b,w,z]
  · have e := eq_of_zero (a := quo (first m t) (span m)) (a' := quo (last m t) (span m))
      (ad_cases _ _) v
    have f := div_mod_at (x := first m t) (span_pos (Γ := (vert m t ≐ zero) :: Γ) m)
    have g := div_mod_at (x := last m t) (span_pos (Γ := (vert m t ≐ zero) :: Γ) m)
    have a := (congrAp2 remF (add_comm _ _) (.eqRefl _)).eqSymm.eqTrans
      (z.andE₂.andE₂.eqTrans (congrAp2 remF ((add_comm _ _).eqTrans
        (congrAdd (congrMul (.eqRefl _) e.eqSymm) (.eqRefl _))) (.eqRefl _)))
    have c := rem_cancel b a
    have p := (Division.div_mod_of_lt b (lt_of_lt_of_le f.andE₂ w)).andE₂.eqSymm.eqTrans
      (c.eqTrans (Division.div_mod_of_lt b (lt_of_lt_of_le g.andE₂ w)).andE₂)
    have l := f.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) e) p).eqTrans g.andE₁.eqSymm)
    exact lt_irrefl _ _ (lt_congr l (.eqRefl _) z.andE₁)
  · exact Order.zero_lt_of_eq_succ u

#print axioms vertical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
