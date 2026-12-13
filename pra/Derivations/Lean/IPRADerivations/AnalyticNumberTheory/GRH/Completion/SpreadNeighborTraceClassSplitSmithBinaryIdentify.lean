import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryShort

/-! All small primitive solutions in the same branch coincide with the computed vector. -/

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

theorem unique_slope (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le one y)
    (u : Γ ⊢[PRAAx] gcd b a ≐ one) (v : Γ ⊢[PRAAx] gcd y x ≐ one)
    (h : Γ ⊢[PRAAx] a*y ≐ b*x) : Γ ⊢[PRAAx] x ≐ a ⋏ y ≐ b := by
  have s := Common.pos_of_one_le hb
  have t := Common.pos_of_one_le hy
  have i := dvd_le' s (gauss s u (dvd_of_eq' s h)) t
  have e := (mul_comm x b).eqTrans (h.eqSymm.eqTrans (mul_comm a y))
  have j := dvd_le' t (gauss t v (dvd_of_eq' t e)) s
  have r := le_antisymm j i
  exact .andI (Common.mul_cancel_eq s (h.eqSymm.eqTrans ((congrMul (.eqRefl _) r).eqTrans (mul_comm _ _)))) r

theorem identify (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] candidate q x y)
    (s : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q) (hm : Γ ⊢[PRAAx] le one m)
    (c : Γ ⊢[PRAAx] short q m a b) (d : Γ ⊢[PRAAx] dvd m (norm x y) ⋏ le (norm x y) (num 4*m)) :
    Γ ⊢[PRAAx] x ≐ a ⋏ y ≐ b := by
  unfold short at c
  ipra_rcases c as ⟨hb,g,f,e,r⟩
  have hy := h.andE₂.andE₂.andE₁
  have z : Γ ⊢[PRAAx] le (norm a b) (num 577*m) := by ipra_le! with [r]
  have v := match_cross hq s hm e d.andE₁ (cross_small hm z d.andE₂) (avoid hq f hy h.andE₂.andE₁)
  exact unique_slope hb hy g h.andE₂.andE₂.andE₂.andE₁ v

theorem transfer (h : Γ ⊢[PRAAx] candidate q x y) (v : Γ ⊢[PRAAx] x ≐ a ⋏ y ≐ b) :
    Γ ⊢[PRAAx] dvd (norm a b) (num 4*(q*q)) := by
  have i := v.andE₁
  have j := v.andE₂
  exact dvd_congr_left (congrAdd (congrMul i i) (congrMul (.eqRefl _) (congrMul j j))) h.andE₂.andE₂.andE₂.andE₂

#print axioms unique_slope
#print axioms identify
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
