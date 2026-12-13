import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryGain

/-! Recover the unreduced height of a conic point from its primitive slope. -/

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

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_quotients gauss eq_of_dvd' dvd_of_eq'
  dvd_mul' dvd_sub' dvd_self' gcd_dvd' coprime_dvd_left coprime_mul gcd_comm_one eq_one_of_coprime_dvd
  pos_of_eq_mul square_of_coprime dvd_le')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_add' dvd_trans')
open Denominator (strip_prime)

theorem height_identity (hy : Γ ⊢[PRAAx] le one y) (h : Γ ⊢[PRAAx] normEq d x y) :
    let a := top x y
    let b := bottom x y
    Γ ⊢[PRAAx] norm a b*y ≐ num 4*d*(b*b) := by
  have z := Common.pos_of_one_le hy
  have s := gcd_pos (B := x) z
  have r := gcd_dvd' (b := x) z
  have a := eq_of_dvd' s r.andE₁
  have b := eq_of_dvd' s r.andE₂
  have k := (congrAdd (congrMul b b) (congrMul (.eqRefl (num 9239)) (congrMul a a))).eqSymm.eqTrans h
  have v := congrMul k (.eqRefl y)
  have e := v.eqTrans (show Γ ⊢[PRAAx] num 4*d*y*y ≐ num 4*d*((gcd y x*bottom x y)*(gcd y x*bottom x y))
    from (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (congrMul a a)))
  refine Common.mul_cancel_eq s (Common.mul_cancel_eq s ?_)
  unfold norm top bottom
  unfold bottom at e
  exact Prf.eqTrans (by ipra_ring) (e.eqTrans (by ipra_ring))

theorem prime_height (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] norm a b ≐ q)
    (e : Γ ⊢[PRAAx] norm a b*y ≐ num 4*(q*q)*(b*b)) :
    Γ ⊢[PRAAx] y ≐ num 4*q*(b*b) :=
  Common.mul_cancel_eq (prime_eq_succ_pred hq)
    ((congrMul h.eqSymm (.eqRefl _)).eqTrans (e.eqTrans (by ipra_ring)))

theorem square_height (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] norm a b ≐ q*q)
    (e : Γ ⊢[PRAAx] norm a b*y ≐ num 4*(q*q)*(b*b)) :
    Γ ⊢[PRAAx] y ≐ num 4*(b*b) :=
  Common.mul_cancel_eq (Common.pos_of_one_le (Common.one_le_mul _ _ (prime_pos hq) (prime_pos hq)))
    ((congrMul h.eqSymm (.eqRefl _)).eqTrans (e.eqTrans (by ipra_ring)))

#print axioms height_identity
#print axioms prime_height
#print axioms square_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
