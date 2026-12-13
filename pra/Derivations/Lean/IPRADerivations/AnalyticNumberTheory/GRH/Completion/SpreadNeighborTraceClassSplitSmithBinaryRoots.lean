import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryCoprimality

/-! Coprime square factors give a primitive representation of the prime. -/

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

def represents (q x y : PTm n) := le one y ⋏ gcd y x ≐ one ⋏ norm x y ≐ q

theorem square_factors (ha : Γ ⊢[PRAAx] le one a) (ht : Γ ⊢[PRAAx] le one t)
    (g : Γ ⊢[PRAAx] gcd t a ≐ one) (h : Γ ⊢[PRAAx] a*t ≐ y*y)
    (r : Γ ⊢[PRAAx] a+num 9239*t ≐ q) :
    Γ ⊢[PRAAx] represents q (gcd a y) (gcd t y) := by
  have u := Common.pos_of_one_le ha
  have v := Common.pos_of_one_le ht
  have i := gcd_pos (B := y) u
  have j := gcd_pos (B := y) v
  have p := square_of_coprime u (gcd_comm_one u g) h
  have s := square_of_coprime v g ((mul_comm _ _).eqTrans h)
  have z := coprime_dvd_left j (gcd_dvd' (b := y) v).andE₁ g
  have w := coprime_dvd_left i (gcd_dvd' (b := y) u).andE₁ (gcd_comm_one u z)
  exact .andI (Order.zero_lt_of_eq_succ j) (.andI (gcd_comm_one j w)
    ((congrAdd p (congrMul (.eqRefl _) s)).eqSymm.eqTrans r))

theorem orient (hq : Γ ⊢[PRAAx] prime q) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] a+b ≐ q) (g : Γ ⊢[PRAAx] a*b ≐ num 9239*(y*y)) :
    Γ ⊢[PRAAx] represents q (gcd a y) (gcd (divideDisc b) y) ⋎
      represents q (gcd b y) (gcd (divideDisc a) y) := by
  have p := disc_prime (Γ := Γ)
  have d := dvd_of_eq' (prime_eq_succ_pred p) g
  ipra_cases (eq_or_ne (rem a (num 9239)) zero) as [f,e] with [hq,ha,hb,h,g,p,d]
  · have r := split_product hq hb ha ((add_comm _ _).eqTrans h) ((mul_comm _ _).eqTrans g) f
    exact .orI₂ (square_factors hb r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂.andE₁ r.andE₂.andE₂.andE₂)
  · have r := split_product hq ha hb h g (strip_prime p e d)
    exact .orI₁ (square_factors ha r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂.andE₁ r.andE₂.andE₂.andE₂)

#print axioms square_factors
#print axioms orient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
