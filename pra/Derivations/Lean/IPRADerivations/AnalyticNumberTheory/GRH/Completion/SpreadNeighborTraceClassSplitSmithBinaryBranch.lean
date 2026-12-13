import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryCount

/-! Every large divisor of 4q² lies on one of two short intervals of multiples. -/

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

theorem divide_scale (hq : Γ ⊢[PRAAx] prime q) (hx : Γ ⊢[PRAAx] le one x)
    (d : Γ ⊢[PRAAx] dvd x (q*a)) :
    Γ ⊢[PRAAx] dvd q x ⋎ dvd x a := by
  ipra_cases (eq_or_ne (rem x q) zero) as [e,b] with [hq,hx,d]
  · exact .orI₁ e
  have u := Common.pos_of_one_le (prime_pos hq)
  have h := eq_of_dvd' (Common.pos_of_one_le hx) d
  have t := strip_prime hq b (dvd_of_eq' (w := a) u h.eqSymm)
  have f := eq_of_dvd' u t
  refine .orI₂ (dvd_of_eq' (w := quo (quo (q*a) x) q) (Common.pos_of_one_le hx) ?_)
  exact Common.mul_cancel_eq u (h.eqTrans ((congrMul (.eqRefl _) f).eqTrans (by ipra_ring)))

theorem branches (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] lt (num 4) x)
    (d : Γ ⊢[PRAAx] dvd x (num 4*(q*q))) :
    Γ ⊢[PRAAx] (dvd q x ⋏ le x (num 4*q)) ⋎ (dvd (q*q) x ⋏ le x (num 4*(q*q))) := by
  have u := Common.pos_of_one_le (prime_pos hq)
  have y := le_trans (Common.one_le_succ _) h
  have z : Γ ⊢[PRAAx] le one (num 4) := by ipra_pos
  have p := Common.one_le_mul _ _ z (prime_pos hq)
  have m := Common.one_le_mul _ _ z (Common.one_le_mul _ _ (prime_pos hq) (prime_pos hq))
  have t := dvd_le' (Common.pos_of_one_le y) d (Common.pos_of_one_le m)
  have b : Γ ⊢[PRAAx] dvd x (q*(q*num 4)) := dvd_congr (by ipra_ring) d
  ipra_cases (divide_scale hq y b) as [e,f] with [hq,u,y,z,p,h,b,t]
  · have g := eq_of_dvd' u e
    have v := eq_of_dvd' (Common.pos_of_one_le y) b
    have w := Common.mul_cancel_eq u (v.eqTrans ((congrMul g (.eqRefl _)).eqTrans
      (show _ ⊢[PRAAx] _ ≐ q*(quo x q * quo (q*(q*num 4)) x) by ipra_ring)))
    have r := pos_of_eq_mul (Common.pos_of_one_le y) g
    have a := dvd_of_eq' r w
    ipra_cases (divide_scale hq (Order.zero_lt_of_eq_succ r) a) as [k,l] with [e,u,y,z,p,g,r,t]
    · have c := eq_of_dvd' u k
      exact .orI₂ (.andI (dvd_of_eq' (w := quo (quo x q) q)
        (Common.pos_of_one_le (Common.one_le_mul _ _ (Order.zero_lt_of_eq_succ u) (Order.zero_lt_of_eq_succ u)))
        (g.eqTrans ((congrMul (.eqRefl _) c).eqTrans (by ipra_ring)))) t)
    · exact .orI₁ (.andI e (le_congr (g.eqSymm) (mul_comm _ _)
        (mul_le_mul_left _ (dvd_le' r l (Common.pos_of_one_le z)))))
  · ipra_cases (divide_scale hq y f) as [e,k] with [y,z,h,p,f]
    · exact .orI₁ (.andI e (dvd_le' (Common.pos_of_one_le y) (dvd_congr (mul_comm _ _) f)
        (Common.pos_of_one_le p)))
    · exact le_lt_absurd _ (dvd_le' (Common.pos_of_one_le y) k (Common.pos_of_one_le z)) h

#print axioms divide_scale
#print axioms branches

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
