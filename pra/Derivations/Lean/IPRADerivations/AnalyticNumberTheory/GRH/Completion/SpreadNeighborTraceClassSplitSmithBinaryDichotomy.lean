import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryOdd

/-! The only possible primitive norms are q and its square. -/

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

theorem cancel_two (hx : Γ ⊢[PRAAx] x ≐ succ (pred x))
    (o : Γ ⊢[PRAAx] par x ≐ one) (d : Γ ⊢[PRAAx] dvd x (two*y)) :
    Γ ⊢[PRAAx] dvd x y := by
  have g := eq_of_dvd' hx d
  have v := (par_mul_odd _ o).eqSymm.eqTrans ((congrAp1 parF g.eqSymm).eqTrans (par_double _))
  exact dvd_of_eq' (w := half (quo (two*y) x)) hx (Common.mul_cancel_eq (Common.succ_pos one)
    (g.eqTrans ((congrMul (.eqRefl _) (even_of v)).eqTrans (by ipra_ring))))

theorem square_divisor (hq : Γ ⊢[PRAAx] prime q) (hx : Γ ⊢[PRAAx] le two x)
    (d : Γ ⊢[PRAAx] dvd x (q*q)) : Γ ⊢[PRAAx] x ≐ q ⋎ x ≐ q*q := by
  have p := le_trans (le_succ_self one) hx
  have u := prime_eq_succ_pred hq
  ipra_cases (divide_scale hq p d) as [f,g] with [hq,p,u,d,hx]
  · have v := eq_of_dvd' u f
    have b := eq_of_dvd' (Common.pos_of_one_le p) d
    have w := Common.mul_cancel_eq u (b.eqTrans ((congrMul v (.eqRefl _)).eqTrans
      (show _ ⊢[PRAAx] _ ≐ q*(quo x q * quo (q*q) x) by ipra_ring)))
    have r := pos_of_eq_mul (Common.pos_of_one_le p) v
    ipra_cases (lt_or_eq_of_le (Order.zero_lt_of_eq_succ r)) as [m,e] with [hq,v,w,r]
    · exact .orI₂ (v.eqTrans (congrMul (.eqRefl _) (prime_eq_of_dvd hq m (dvd_of_eq' r w))))
    · exact .orI₁ (v.eqTrans ((congrMul (.eqRefl _) e.eqSymm).eqTrans (by ipra_ring)))
  · exact .orI₁ (prime_eq_of_dvd hq hx g)

theorem dichotomy (hq : Γ ⊢[PRAAx] prime q) (o : Γ ⊢[PRAAx] par q ≐ one)
    (h : Γ ⊢[PRAAx] candidate q x y) :
    Γ ⊢[PRAAx] norm x y ≐ q ⋎ norm x y ≐ q*q := by
  have z := h.andE₂.andE₂
  have a := norm_positive x z.andE₁
  have b := candidate_odd o h
  have v : Γ ⊢[PRAAx] dvd (norm x y) (two*(two*(q*q))) := dvd_congr (by ipra_ring) z.andE₂.andE₂
  exact square_divisor hq (le_trans (by ipra_le!) (norm_lower x z.andE₁)) (cancel_two a b (cancel_two a b v))

#print axioms cancel_two
#print axioms square_divisor
#print axioms dichotomy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
