import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryCompare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryCross

/-! Two primitive norm multiples, one at each scale, certify rank-one separation without enumeration. -/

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

theorem rule_out (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] candidate q x y)
    (m' : Γ ⊢[PRAAx] m ≐ q ⋎ m ≐ q*q) (hm : Γ ⊢[PRAAx] le one m)
    (c : Γ ⊢[PRAAx] certificate q m a b)
    (d : Γ ⊢[PRAAx] dvd m (norm x y) ⋏ le (norm x y) (num 4*m)) :
    Γ ⊢[PRAAx] Fm.bot := by
  unfold certificate at c
  ipra_rcases c as ⟨hb,g,f,e,t,r⟩
  have hy := h.andE₂.andE₂.andE₁
  have v := match_cross hq m' hm e d.andE₁ (cross_small hm r d.andE₂) (avoid hq f hy h.andE₂.andE₁)
  exact le_lt_absurd _ (le_trans (compare hb hy g v) d.andE₂) t

theorem contradict (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] candidate q x y)
    (c : Γ ⊢[PRAAx] certificate q q a b) (d : Γ ⊢[PRAAx] certificate q (q*q) i j) :
    Γ ⊢[PRAAx] Fm.bot := by
  have u := prime_pos hq
  have t := h.andE₂.andE₂
  have v := lt_of_lt_of_le (by ipra_le! : Γ ⊢[PRAAx] lt (num 4) (num 9239)) (norm_lower x t.andE₁)
  exact .orE (branches hq v t.andE₂.andE₂)
    (rule_out hq.wk h.wk (.orI₁ (.eqRefl _)) u.wk c.wk Prf.hyp0)
    (rule_out hq.wk h.wk (.orI₂ (.eqRefl _)) (Common.one_le_mul _ _ u.wk u.wk) d.wk Prf.hyp0)

theorem certified_count (s e : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (c : Γ ⊢[PRAAx] certificate q q a b) (d : Γ ⊢[PRAAx] certificate q (q*q) i j) :
    Γ ⊢[PRAAx] le two (classCount s e q) := by
  refine Denominator.two_classes_of_nonrelation s e hq (zero_le _) (half_pos _ _) (.impI ?_)
  have g := iso_sound s e hq.wk (zero_le _) hq.wk (half_pos _ _) (i := zero)
    (Prf.hyp0 (φ := related s e q zero q one))
  exact contradict hq.wk (necessary s e (prime_pos hq.wk) hq.wk g) c.wk d.wk

#print axioms rule_out
#print axioms contradict
#print axioms certified_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
