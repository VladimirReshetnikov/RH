import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinarySplit

/-! The two small roots up to sign coincide once the doubled first entry is prime to q. -/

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

theorem cross_dvd (hm : Γ ⊢[PRAAx] le one m)
    (a' : Γ ⊢[PRAAx] dvd m (norm a b)) (x' : Γ ⊢[PRAAx] dvd m (norm x y))
    (h : Γ ⊢[PRAAx] a*y ≐ b*x + d) : Γ ⊢[PRAAx] dvd m ((a*y+b*x)*d) := by
  have u := Common.pos_of_one_le hm
  have e : Γ ⊢[PRAAx] norm a b*(y*y) ≐ (a*y+b*x)*d + norm x y*(b*b) := by
    unfold norm
    ipra_lc 𝔞 (a*y+b*x) * natEq h
  exact dvd_sub' u (dvd_congr e (dvd_mul' u _ a')) (dvd_mul' u _ x')

theorem both (hq : Γ ⊢[PRAAx] prime q) (m' : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q)
    (s : Γ ⊢[PRAAx] lt (A+B) m) (g : Γ ⊢[PRAAx] A ≐ B+d) (p : Γ ⊢[PRAAx] lt zero d)
    (h : Γ ⊢[PRAAx] dvd m ((A+B)*d)) :
    Γ ⊢[PRAAx] dvd q (two*A) ⋏ dvd q (two*B) := by
  have r := small_product hq m' p (by ipra_le! with [s,g]) h
  have t := small_product hq m' (by ipra_le! with [p,g]) s (dvd_congr (mul_comm _ _) h)
  have u := Common.pos_of_one_le (prime_pos hq)
  have e : Γ ⊢[PRAAx] A+B+d ≐ two*A := by ipra_lc -natEq g
  have f : Γ ⊢[PRAAx] A+B ≐ two*B+d := by ipra_lc natEq g
  exact .andI (dvd_congr e (dvd_add' u r t)) (dvd_sub' u (dvd_congr f r) t)

theorem match_cross (hq : Γ ⊢[PRAAx] prime q) (m' : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q)
    (hm : Γ ⊢[PRAAx] le one m) (d : Γ ⊢[PRAAx] dvd m (norm a b)) (e : Γ ⊢[PRAAx] dvd m (norm x y))
    (s : Γ ⊢[PRAAx] lt (a*y+b*x) m) (f : Γ ⊢[PRAAx] neg (dvd q (two*(a*y)))) :
    Γ ⊢[PRAAx] a*y ≐ b*x := by
  ipra_cases (lt_or_le (b*x) (a*y)) as [p,u] with [hq,m',hm,d,e,s,f]
  · have g := eq_add_of_le (le_of_lt p)
    exact .botE _ (f.impE (both hq m' s g (Common.one_le_monus_of_lt _ _ p) (cross_dvd hm d e g)).andE₁)
  ipra_cases (lt_or_le (a*y) (b*x)) as [p,v] with [hq,m',hm,d,e,s,f,u]
  · have g := eq_add_of_le (le_of_lt p)
    have r := lt_congr (add_comm _ _) (.eqRefl _) s
    have z := (mul_comm x b).eqTrans (g.eqTrans (congrAdd (mul_comm a y) (.eqRefl _)))
    have t := dvd_congr (congrMul (congrAdd (mul_comm x b) (mul_comm y a)) (.eqRefl _)) (cross_dvd hm e d z)
    exact .botE _ (f.impE (both hq m' r g (Common.one_le_monus_of_lt _ _ p) t).andE₂)
  · exact le_antisymm u v

#print axioms cross_dvd
#print axioms both
#print axioms match_cross

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
