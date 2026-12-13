import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryHeight

/-! The weighted norm of the collision is divisible by the prescribed modulus. -/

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

theorem weighted (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (d : Γ ⊢[PRAAx] dvd m (t*t + num 9239))
    (h : Γ ⊢[PRAAx] rem (x*x) m ≐ rem ((t*y)*(t*y)) m) :
    Γ ⊢[PRAAx] dvd m (norm x y) := by
  have a := rem_add_congr hm h (.eqRefl (rem (num 9239*(y*y)) m))
  have b : Γ ⊢[PRAAx] rem (t*t + num 9239) m ≐ rem zero m := d.eqTrans (rem_zero m).eqSymm
  have c := rem_mul_congr2 hm b (.eqRefl (rem (y*y) m))
  have e : Γ ⊢[PRAAx] (t*y)*(t*y) + num 9239*(y*y) ≐ (t*t + num 9239)*(y*y) := by ipra_ring
  exact a.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans
    (c.eqTrans ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero m))))

theorem rectangle (hm : Γ ⊢[PRAAx] lt (num 9239) m) (d : Γ ⊢[PRAAx] dvd m (t*t + num 9239)) :
    let a := horiz m t
    let b := vert m t
    Γ ⊢[PRAAx] le one b ⋏ dvd m (norm a b) ⋏ le (norm a b) (num 493*m) := by
  have h := le_trans (Common.one_le_succ _) hm
  have u := Common.pos_of_one_le h
  have f := span_pos (Γ := Γ) m
  have z := collision t u
  have j := z.andE₂.andE₁
  have i := le_trans (le_of_lt z.andE₁) j
  have a := le_of_diff (ad_cases _ _) (le_of_lt (rem_lt' f (first m t))) (le_of_lt (rem_lt' f (last m t)))
  have b := le_of_diff (ad_cases _ _) (Division.quo_mono f i) (Division.quo_mono f j)
  exact .andI (vertical t hm) (.andI
    (weighted u d (congr_sq u z.andE₂.andE₂ (ad_cases _ _) (ad_cases _ _))) (diameter h a b))

#print axioms weighted
#print axioms rectangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
