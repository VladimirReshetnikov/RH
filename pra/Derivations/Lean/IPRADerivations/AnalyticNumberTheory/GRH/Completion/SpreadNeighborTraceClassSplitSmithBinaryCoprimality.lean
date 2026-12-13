import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryFactors

/-! Two positive summands of a prime are coprime. Removing the discriminant preserves coprimality. -/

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

theorem summands (hq : Γ ⊢[PRAAx] prime q) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] a+b ≐ q) : Γ ⊢[PRAAx] gcd a b ≐ one := by
  have z := gcd_prime hq (unit_of_interval hq hb (by ipra_le! with [h,ha]))
  have s := Common.pos_of_one_le ha
  have u := gcd_pos (B := b) s
  have t := gcd_dvd' (b := b) s
  have f := dvd_congr h (dvd_add' u t.andE₁ t.andE₂)
  exact eq_one_of_coprime_dvd u (coprime_dvd_left u f z) t.andE₂

def divideDisc (b : PTm n) := quo b (num 9239)

theorem split_product (hq : Γ ⊢[PRAAx] prime q)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] a+b ≐ q) (g : Γ ⊢[PRAAx] a*b ≐ num 9239*(y*y))
    (d : Γ ⊢[PRAAx] dvd (num 9239) b) :
    let t := divideDisc b
    Γ ⊢[PRAAx] le one t ⋏ gcd t a ≐ one ⋏ a*t ≐ y*y ⋏ a+num 9239*t ≐ q := by
  have u := prime_eq_succ_pred (disc_prime (Γ := Γ))
  have e := eq_of_dvd' u d
  have s := pos_of_eq_mul (Common.pos_of_one_le hb) e
  have f := coprime_dvd_left s (dvd_of_eq' s (e.eqTrans (mul_comm _ _)))
    (gcd_comm_one (Common.pos_of_one_le hb) (summands hq ha hb h))
  have r := (congrMul (.eqRefl a) e.eqSymm).eqTrans g
  exact .andI (Order.zero_lt_of_eq_succ s) (.andI f (.andI
    (Common.mul_cancel_eq u (Prf.eqTrans (by unfold divideDisc; ipra_ring) r))
    ((congrAdd (.eqRefl a) e.eqSymm).eqTrans h)))

#print axioms summands
#print axioms split_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
