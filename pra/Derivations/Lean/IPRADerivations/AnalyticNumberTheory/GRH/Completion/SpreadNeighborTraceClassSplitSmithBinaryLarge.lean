import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryFour

/-! Reducing the prime norm modulo 9239 puts the first coordinate in one of two residue classes. -/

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

theorem first_large (hQ : Γ ⊢[PRAAx] le one Q) (prog : Γ ⊢[PRAAx] rem q (progression Q) ≐ one)
    (a : Γ ⊢[PRAAx] le one i) (h : Γ ⊢[PRAAx] norm i j ≐ q) :
    Γ ⊢[PRAAx] i ≐ one ⋎ le (num 9238) i := by
  have e := progression_factor hQ prog
  have t := eq_add_of_le a
  have p := disc_prime (Γ := Γ)
  have u := prime_eq_succ_pred p
  have f : Γ ⊢[PRAAx] monus i one*(i+one) + num 9239*(j*j) ≐ num 9239*(two*multiplier q Q) := by
    unfold norm at h
    ipra_lc natEq h + natEq e - 𝔞 (i+one)*natEq t
  have d := dvd_sub' u (dvd_of_eq' u f) (dvd_of_eq' (w := j*j) u (.eqRefl _))
  ipra_cases (lt_or_eq_of_le a) as [g,r] with [u,p,t,d]
  · ipra_cases (eq_or_ne (rem (monus i one) (num 9239)) zero) as [v,b] with [u,p,t,d,g]
    · have z := dvd_le' u v (Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ g))
      exact .orI₂ (by ipra_le! with [t,z])
    · have z := dvd_le' u (strip_prime p b d) (Common.pos_of_one_le (by ipra_le!))
      exact .orI₂ (by ipra_le! with [z])
  · exact .orI₁ r.eqSymm

theorem second_large (b : Γ ⊢[PRAAx] le one j) (f : Γ ⊢[PRAAx] par j ≐ zero) :
    Γ ⊢[PRAAx] le (num 4) (j*j) := by
  have d : Γ ⊢[PRAAx] le two j := by
    ipra_cases (lt_or_eq_of_le b) as [s,t] with [f]
    · exact s
    · exact even_ne_odd (k := half j) (m := zero) _ ((even_of f).eqSymm.eqTrans (t.eqSymm.eqTrans (by ipra_ring)))
  exact le_congr (by ipra_ring) (.eqRefl _) (le_trans (mul_le_mul_right _ d) (mul_le_mul_left _ d))

#print axioms first_large
#print axioms second_large

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
