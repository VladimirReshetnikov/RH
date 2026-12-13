import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryScale

/-! The rectangular search and content removal give canonical short vectors at both powers. -/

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


def short (q m a b : PTm n) :=
  le one b ⋏ gcd b a ≐ one ⋏ neg (dvd q (two*a)) ⋏ dvd m (norm a b) ⋏ le (norm a b) (num 493*m)

def abscissa (m t : PTm n) := top (horiz m t) (vert m t)
def ordinate (m t : PTm n) := bottom (horiz m t) (vert m t)
def lengthSq (m t : PTm n) := norm (abscissa m t) (ordinate m t)

theorem compute_short (hq : Γ ⊢[PRAAx] prime q) (large : Γ ⊢[PRAAx] lt (num 9239) q)
    (s : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q) (d : Γ ⊢[PRAAx] dvd m (t*t + num 9239)) :
    Γ ⊢[PRAAx] short q m (abscissa m t) (ordinate m t) := by
  have u := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right q (prime_pos hq))
  have v : Γ ⊢[PRAAx] le q m ⋏ le m (q*q) := by
    ipra_cases s as [f,g] with [u]
    · exact .andI (le_congr (.eqRefl _) f.eqSymm (le_refl _)) (le_congr f.eqSymm (.eqRefl _) u)
    · exact .andI (le_congr (.eqRefl _) g.eqSymm u) (le_congr g.eqSymm (.eqRefl _) (le_refl _))
  have r := rectangle (lt_of_lt_of_le large v.andE₁) d
  have w := cancel_content hq s v.andE₂ r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂
  have b := unit_of_interval hq w.andE₁ (under_prime v.andE₂ w.andE₁ w.andE₂.andE₂.andE₂)
  exact .andI w.andE₁ (.andI w.andE₂.andE₁
    (.andI (double_unit hq large b (to_prime hq s w.andE₂.andE₂.andE₁)) w.andE₂.andE₂))

theorem chart_short (hq : Γ ⊢[PRAAx] prime q) (hQ : Γ ⊢[PRAAx] le one Q)
    (a : Γ ⊢[PRAAx] rem q (progression Q) ≐ one) :
    let t := radical q Q
    Γ ⊢[PRAAx] short q q (abscissa q t) (ordinate q t) ⋏
      short q (q*q) (abscissa (q*q) t) (ordinate (q*q) t) := by
  have d := radical_square hq hQ a
  have b := above_disc hq hQ a
  exact .andI (compute_short hq b (.orI₁ (.eqRefl _)) (to_prime hq (.orI₂ (.eqRefl _)) d))
    (compute_short hq b (.orI₂ (.eqRefl _)) d)

#print axioms compute_short
#print axioms chart_short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
