import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryBranch

/-! A product divisible by the prime or its square, with one factor prime to it, forces the full modulus on the other. -/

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

theorem strip_square (hq : Γ ⊢[PRAAx] prime q) (f : Γ ⊢[PRAAx] neg (dvd q a))
    (h : Γ ⊢[PRAAx] dvd (q*q) (a*b)) : Γ ⊢[PRAAx] dvd (q*q) b := by
  have p := Common.pos_of_one_le (prime_pos hq)
  have s := Common.pos_of_one_le (Common.one_le_mul _ _ (prime_pos hq) (prime_pos hq))
  have d := strip_prime hq f (dvd_trans' p s (dvd_of_eq' (w := q) p (.eqRefl _)) h)
  have t := eq_of_dvd' p d
  have v := eq_of_dvd' s h
  have e : Γ ⊢[PRAAx] a*quo b q ≐ q*quo (a*b) (q*q) :=
    Common.mul_cancel_eq p (Prf.eqTrans (by ipra_ring)
      ((congrMul (.eqRefl a) t.eqSymm).eqTrans (v.eqTrans (by ipra_ring))))
  have u := eq_of_dvd' p (strip_prime hq f (dvd_of_eq' p e))
  exact dvd_of_eq' (w := quo (quo b q) q) s (t.eqTrans ((congrMul (.eqRefl _) u).eqTrans (by ipra_ring)))

theorem small_product (hq : Γ ⊢[PRAAx] prime q)
    (m' : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q)
    (hb : Γ ⊢[PRAAx] lt zero b) (sb : Γ ⊢[PRAAx] lt b m)
    (d : Γ ⊢[PRAAx] dvd m (a*b)) : Γ ⊢[PRAAx] dvd q a := by
  ipra_cases (eq_or_ne (rem a q) zero) as [e,f] with [hq,m',hb,sb,d]
  · exact e
  have p := prime_pos hq
  ipra_cases m' as [r,s] with [hq,p,hb,sb,d,f]
  · exact le_lt_absurd _ (dvd_le' (Common.pos_of_one_le p) (strip_prime hq f (dvd_congr_left r d))
      (Common.pos_of_one_le hb)) (lt_congr (.eqRefl _) r sb)
  · exact le_lt_absurd _ (dvd_le' (Common.pos_of_one_le (Common.one_le_mul _ _ p p))
      (strip_square hq f (dvd_congr_left s d)) (Common.pos_of_one_le hb)) (lt_congr (.eqRefl _) s sb)

#print axioms strip_square
#print axioms small_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
