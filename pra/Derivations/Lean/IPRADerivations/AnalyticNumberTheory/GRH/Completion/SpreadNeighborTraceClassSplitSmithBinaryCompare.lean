import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryBranch

/-! A primitive representative excludes all shorter representatives of its slope. -/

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

theorem compare (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le one y)
    (c : Γ ⊢[PRAAx] gcd b a ≐ one) (h : Γ ⊢[PRAAx] a*y ≐ b*x) :
    Γ ⊢[PRAAx] le (norm a b) (norm x y) := by
  have u := Common.pos_of_one_le hb
  have v := dvd_le' u (gauss u c (dvd_of_eq' u h)) (Common.pos_of_one_le hy)
  have t := le_trans (mul_le_mul_right b v) (mul_le_mul_left _ v)
  have g : Γ ⊢[PRAAx] (y*y)*norm a b ≐ (b*b)*norm x y := by
    unfold norm
    ipra_lc 𝔞 (a*y+b*x) * natEq h
  exact Common.mul_cancel_le (Common.one_le_mul _ _ hy hy)
    (le_congr g.eqSymm (.eqRefl _) (mul_le_mul_right _ t))

def certificate (q m a b : PTm n) :=
  le one b ⋏ gcd b a ≐ one ⋏ neg (dvd q (two*a)) ⋏ dvd m (norm a b) ⋏
    lt (num 4*m) (norm a b) ⋏ le (norm a b) (num 577*m)

theorem avoid (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] neg (dvd q (two*a)))
    (hy : Γ ⊢[PRAAx] le one y) (s : Γ ⊢[PRAAx] le (num 48*y) q) :
    Γ ⊢[PRAAx] neg (dvd q (two*(a*y))) := by
  have d : Γ ⊢[PRAAx] lt y q := by ipra_le! with [hy,s]
  have t : Γ ⊢[PRAAx] two*(a*y) ≐ two*a*y := by ipra_ring
  exact .impI (le_lt_absurd _ (dvd_le' (Common.pos_of_one_le (prime_pos hq.wk))
    (strip_prime hq.wk h.wk (dvd_congr t.wk Prf.hyp0)) (Common.pos_of_one_le hy.wk)) d.wk)

#print axioms compare
#print axioms avoid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
