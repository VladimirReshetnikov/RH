import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryUnique

/-! In the square branch the primitive ordinate is exactly twice the product of the prime coordinates. -/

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

theorem oriented_product (hq : Γ ⊢[PRAAx] prime q) (c : Γ ⊢[PRAAx] short q q i j)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] a+b ≐ q) (g : Γ ⊢[PRAAx] a*b ≐ num 9239*(y*y)) :
    Γ ⊢[PRAAx] y*y ≐ i*i*(j*j) := by
  have p := disc_prime (Γ := Γ)
  have d := dvd_of_eq' (prime_eq_succ_pred p) g
  ipra_cases (eq_or_ne (rem a (num 9239)) zero) as [f,e] with [hq,ha,hb,h,g,p,d,c]
  · have r := split_product hq hb ha ((add_comm _ _).eqTrans h) ((mul_comm _ _).eqTrans g) f
    exact product_root hq c hb r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂.andE₁ r.andE₂.andE₂.andE₂
  · have r := split_product hq ha hb h g (strip_prime p e d)
    exact product_root hq c ha r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂.andE₁ r.andE₂.andE₂.andE₂

theorem square_ordinate (hq : Γ ⊢[PRAAx] prime q) (o : Γ ⊢[PRAAx] par q ≐ one)
    (c : Γ ⊢[PRAAx] short q q i j) (hy : Γ ⊢[PRAAx] le one y) (h : Γ ⊢[PRAAx] norm x y ≐ q*q) :
    Γ ⊢[PRAAx] y ≐ two*(i*j) := by
  have r := factors o hy h
  have k := oriented_product hq c r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂.andE₁ r.andE₂.andE₂.andE₂
  have z := DiophantineNumberTheory.Coprime.sq_inj (x := half y) (y := i*j) (k.eqTrans (by ipra_ring))
  exact (even_of (order_parity o h).andE₂).eqTrans (congrMul (.eqRefl _) z)

#print axioms oriented_product
#print axioms square_ordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
