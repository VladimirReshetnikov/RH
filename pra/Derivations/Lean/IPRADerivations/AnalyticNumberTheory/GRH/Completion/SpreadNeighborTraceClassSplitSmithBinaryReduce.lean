import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryNatural

/-! Reduce the slope of the conic point. The primitive norm divides four times the square scale. -/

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

def norm (x y : PTm n) := x*x + num 9239*(y*y)
ipra_subst norm

theorem norm_lower (x : PTm n) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le (num 9239) (norm x y) := by
  have h := Common.one_le_mul _ _ hy hy
  unfold norm
  ipra_le! with [h]

theorem norm_positive (x : PTm n) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] norm x y ≐ succ (pred (norm x y)) :=
  Common.pos_of_one_le (le_trans (by ipra_pos) (norm_lower x hy))

theorem norm_coprime (hy : Γ ⊢[PRAAx] le one y) (h : Γ ⊢[PRAAx] gcd y x ≐ one) :
    Γ ⊢[PRAAx] gcd (norm x y) y ≐ one := by
  have z := Common.pos_of_one_le hy
  have g := gcd_pos (B := norm x y) z
  have r := gcd_dvd' (b := norm x y) z
  have a := coprime_dvd_left g r.andE₁ (coprime_mul z h h)
  have b := dvd_congr (show Γ ⊢[PRAAx] y*(num 9239*y) ≐ num 9239*(y*y) by ipra_ring)
    (dvd_mul' g _ r.andE₁)
  exact gcd_comm_one (norm_positive x hy) (eq_one_of_coprime_dvd g a (dvd_sub' g r.andE₂ b))

def top (x y : PTm n) := quo x (gcd y x)
def bottom (x y : PTm n) := quo y (gcd y x)

theorem reduced_norm (hy : Γ ⊢[PRAAx] le one y) (h : Γ ⊢[PRAAx] normEq d x y) :
    let m := top x y
    let n := bottom x y
    Γ ⊢[PRAAx] le one n ⋏ gcd n m ≐ one ⋏ dvd (norm m n) (num 4*d) := by
  let m := top x y
  let t := bottom x y
  let g := gcd y x
  have z := Common.pos_of_one_le hy
  have s := gcd_pos (B := x) z
  have r := gcd_dvd' (b := x) z
  have a := eq_of_dvd' s r.andE₁
  have b := eq_of_dvd' s r.andE₂
  have l := Order.zero_lt_of_eq_succ (pos_of_eq_mul z a)
  have c := coprime_quotients (c := x) z
  have e : Γ ⊢[PRAAx] t*(num 4*d) ≐ norm m t*g := by
    unfold normEq at h
    have k := (congrMul (.eqRefl (num 4*d)) a).eqSymm.eqTrans
      (h.eqSymm.eqTrans (congrAdd (congrMul b b) (congrMul (.eqRefl _) (congrMul a a))))
    refine Common.mul_cancel_eq s ?_
    unfold norm m t g top bottom
    exact Prf.eqTrans (by ipra_ring) (k.eqTrans (by ipra_ring))
  have u := norm_positive m l
  exact .andI l (.andI c (gauss u (norm_coprime l c) (dvd_of_eq' u e)))

#print axioms norm_lower
#print axioms norm_positive
#print axioms norm_coprime
#print axioms reduced_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
