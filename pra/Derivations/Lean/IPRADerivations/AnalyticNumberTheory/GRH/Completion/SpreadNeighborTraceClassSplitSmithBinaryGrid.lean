import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryMass

/-! A rectangular pigeonhole search for both moduli of the split chart. -/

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

open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (ad ad_cases congr_sq rem_cancel le_of_diff eq_of_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2 shift_pos)
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

def span (m : PTm n) := num 10 * (isqrt m + one)

def label : PTm 2 :=
  rem (rem (var 0) (span (fstT (var 1))) + sndT (var 1) * quo (var 0) (span (fstT (var 1))))
    (fstT (var 1))

theorem label_at (i m t : PTm n) : Γ ⊢[PRAAx] inst2 label i (pairT m t) ≐
    rem (rem i (span m) + t * quo i (span m)) m := by
  have e : inst2 label i (pairT m t) = rem (rem i (span (fstT (pairT m t))) +
      sndT (pairT m t) * quo i (span (fstT (pairT m t)))) (fstT (pairT m t)) := by
    simp [inst2, label, span, subst_ap1, one]
  rw [e]
  have b : Γ ⊢[PRAAx] span (fstT (pairT m t)) ≐ span m :=
    congrMul (.eqRefl _) (congrAdd (congrAp1 isqrtF (fst_pair m t)) (.eqRefl _))
  exact congrAp2 remF (congrAdd (congrAp2 remF (.eqRefl _) b)
    (congrMul (snd_pair m t) (congrAp2 quoF (.eqRefl _) b))) (fst_pair m t)

def first (m t : PTm n) := phpI label m (pairT m t)
def last (m t : PTm n) := phpJ label m (pairT m t)
def horiz (m t : PTm n) := ad (rem (first m t) (span m)) (rem (last m t) (span m))
def vert (m t : PTm n) := ad (quo (first m t) (span m)) (quo (last m t) (span m))

theorem collision (t : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    let i := first m t
    let j := last m t
    Γ ⊢[PRAAx] lt i j ⋏ le j m ⋏
      rem (rem i (span m) + t * quo i (span m)) m ≐ rem (rem j (span m) + t * quo j (span m)) m := by
  have hr : Γ ⊢[PRAAx] Permutation.rangeAll label m (pairT m t) := by
    refine .allI ?_
    rw [shift_pairT]
    exact lt_congr (label_at _ _ _).eqSymm (.eqRefl _) (rem_lt' (shift_pos hm) _)
  have ph := pigeonhole (S := label) hr
  exact .andI ph.andE₁ (.andI ph.andE₂.andE₁ ((label_at _ _ _).eqSymm.eqTrans
    (ph.andE₂.andE₂.eqTrans (label_at _ _ _))))

#print axioms label_at
#print axioms collision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
