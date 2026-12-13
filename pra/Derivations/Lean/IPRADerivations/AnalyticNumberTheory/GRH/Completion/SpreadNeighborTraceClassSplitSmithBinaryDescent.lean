import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryRoots

/-! A primitive representation at the square yields a primitive representation at the prime. -/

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

theorem descend (hq : Γ ⊢[PRAAx] prime q) (o : Γ ⊢[PRAAx] par q ≐ one)
    (hy : Γ ⊢[PRAAx] le one y) (h : Γ ⊢[PRAAx] norm x y ≐ q*q) :
    let a := minor q x
    let b := major q x
    let t := half y
    Γ ⊢[PRAAx] represents q (gcd a t) (gcd (divideDisc b) t) ⋎
      represents q (gcd b t) (gcd (divideDisc a) t) := by
  have v := factors o hy h
  exact orient hq v.andE₁ v.andE₂.andE₁ v.andE₂.andE₂.andE₁ v.andE₂.andE₂.andE₂

theorem prime_candidate (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] represents q x y) :
    Γ ⊢[PRAAx] candidate q x y := by
  have d := dvd_of_eq' (w := num 4*q) (prime_eq_succ_pred hq)
    (show Γ ⊢[PRAAx] num 4*(q*q) ≐ q*(num 4*q) by ipra_ring)
  have z := dvd_congr_left h.andE₂.andE₂.eqSymm d
  have b := box (prime_pos hq) h.andE₁ z
  exact .andI b.andE₁ (.andI b.andE₂ (.andI h.andE₁ (.andI h.andE₂.andE₁ z)))

theorem detect (hq : Γ ⊢[PRAAx] prime q) (c : Γ ⊢[PRAAx] short q q a b)
    (h : Γ ⊢[PRAAx] represents q x y) : Γ ⊢[PRAAx] norm a b ≐ q := by
  have e := h.andE₂.andE₂
  have d := dvd_congr e.eqSymm (dvd_self' (prime_eq_succ_pred hq))
  have t : Γ ⊢[PRAAx] le (norm x y) (num 4*q) := by ipra_le! with [e]
  have v := identify hq (prime_candidate hq h) (.orI₁ (.eqRefl _)) (prime_pos hq) c (.andI d t)
  exact (congrAdd (congrMul v.andE₁ v.andE₁)
    (congrMul (.eqRefl (num 9239)) (congrMul v.andE₂ v.andE₂))).eqSymm.eqTrans e

#print axioms descend
#print axioms prime_candidate
#print axioms detect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
