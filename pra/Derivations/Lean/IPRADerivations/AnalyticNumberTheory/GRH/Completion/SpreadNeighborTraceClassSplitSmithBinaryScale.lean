import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryPosition

/-! Dividing out the common factor preserves the norm multiple at both chart scales. -/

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

theorem remove (hq : Γ ⊢[PRAAx] prime q) (s : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q)
    (b : Γ ⊢[PRAAx] neg (dvd q a)) (d : Γ ⊢[PRAAx] dvd m (a*x)) :
    Γ ⊢[PRAAx] dvd m x := by
  ipra_cases s as [f,g] with [hq,b,d]
  · exact dvd_congr_left f.eqSymm (strip_prime hq b (dvd_congr_left f d))
  · exact dvd_congr_left g.eqSymm (strip_square hq b (dvd_congr_left g d))

theorem to_prime (hq : Γ ⊢[PRAAx] prime q) (s : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q)
    (d : Γ ⊢[PRAAx] dvd m x) : Γ ⊢[PRAAx] dvd q x := by
  have p := Common.pos_of_one_le (prime_pos hq)
  have z := Common.pos_of_one_le (Common.one_le_mul _ _ (prime_pos hq) (prime_pos hq))
  ipra_cases s as [f,g] with [p,z,d]
  · exact dvd_congr_left f d
  · exact dvd_trans' p z (dvd_of_eq' (w := q) p (.eqRefl _)) (dvd_congr_left g d)

theorem cancel_content (hq : Γ ⊢[PRAAx] prime q) (s : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q)
    (hm : Γ ⊢[PRAAx] le m (q*q)) (hy : Γ ⊢[PRAAx] le one y)
    (d : Γ ⊢[PRAAx] dvd m (norm x y)) (w : Γ ⊢[PRAAx] le (norm x y) (num 493*m)) :
    let a := top x y
    let b := bottom x y
    Γ ⊢[PRAAx] le one b ⋏ gcd b a ≐ one ⋏ dvd m (norm a b) ⋏ le (norm a b) (num 493*m) := by
  have z := Common.pos_of_one_le hy
  have r := gcd_dvd' (b := x) z
  have u := gcd_pos (B := x) z
  have a := eq_of_dvd' u r.andE₁
  have b := eq_of_dvd' u r.andE₂
  have l := Order.zero_lt_of_eq_succ (pos_of_eq_mul z a)
  have g := Order.zero_lt_of_eq_succ u
  have v := unit_of_interval hq g (lt_of_le_of_lt (dvd_le' u r.andE₁ z) (under_prime hm hy w))
  have f : Γ ⊢[PRAAx] norm x y ≐ gcd y x * (gcd y x * norm (top x y) (bottom x y)) := by
    unfold norm top bottom
    exact (congrAdd (congrMul b b) (congrMul (.eqRefl _) (congrMul a a))).eqTrans (by ipra_ring)
  have t := remove hq s v (remove hq s v (dvd_congr f d))
  have p := le_congr f (.eqRefl _) w
  have h := mul_le_mul_right (norm (top x y) (bottom x y)) (Common.one_le_mul _ _ g g)
  exact .andI l (.andI (coprime_quotients (c := x) z) (.andI t
    (le_trans (le_congr (one_mul _) (mul_assoc _ _ _) h) p)))

#print axioms remove
#print axioms to_prime
#print axioms cancel_content

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
