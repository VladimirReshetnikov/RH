import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryLabel

/-! A short positive second coordinate is a unit modulo the split prime. -/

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

theorem unit_of_interval (hq : Γ ⊢[PRAAx] prime q) (hy : Γ ⊢[PRAAx] le one y) (w : Γ ⊢[PRAAx] lt y q) :
    Γ ⊢[PRAAx] neg (dvd q y) :=
  .impI (le_lt_absurd _ (dvd_le' (Common.pos_of_one_le (prime_pos hq.wk)) Prf.hyp0
    (Common.pos_of_one_le hy.wk)) w.wk)

theorem under_prime (hm : Γ ⊢[PRAAx] le m (q*q)) (hy : Γ ⊢[PRAAx] le one y)
    (w : Γ ⊢[PRAAx] le (norm x y) (num 493*m)) :
    Γ ⊢[PRAAx] lt y q := by
  ipra_cases (lt_or_le y q) as [r,s] with [hm,hy,w]
  · exact r
  have a := le_trans hm (le_trans (mul_le_mul_right _ s) (mul_le_mul_left _ s))
  have b := Common.one_le_mul _ _ hy hy
  unfold norm at w
  have z : le q y :: Γ ⊢[PRAAx] le one zero := by
    ipra_le sl w + 493 * sl a + 8746 * sl b + 8745 + 𝔞 x * 𝔞 x
  exact lt_zero_absurd _ z

theorem double_unit (hq : Γ ⊢[PRAAx] prime q) (large : Γ ⊢[PRAAx] lt (num 9239) q)
    (b : Γ ⊢[PRAAx] neg (dvd q y)) (d : Γ ⊢[PRAAx] dvd q (norm x y)) :
    Γ ⊢[PRAAx] neg (dvd q (two*x)) := by
  have a := unit_of_interval hq (by ipra_pos : Γ ⊢[PRAAx] le one two) (by ipra_le! with [large])
  have c := unit_of_interval hq (by ipra_pos) large
  refine .impI ?_
  have u := Common.pos_of_one_le (prime_pos (hq.wk (ψ := dvd q (two*x))))
  have g := strip_prime hq.wk a.wk (Prf.hyp0 (Γ := Γ) (φ := dvd q (two*x)))
  have e : dvd q (two*x) :: Γ ⊢[PRAAx] norm x y ≐ num 9239*(y*y) + x*x := add_comm _ _
  have f := dvd_sub' u (dvd_congr e d.wk) (dvd_mul' u _ g)
  exact b.wk.impE (strip_prime hq.wk b.wk (strip_prime hq.wk c.wk f))

#print axioms unit_of_interval
#print axioms under_prime
#print axioms double_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
