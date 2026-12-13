import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeTensor

/-! Identity and integral matrices under tensoring with the cyclotomic identity. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedKroneckerDeterminant
open SpreadCodedTowerHenselSeed (rightMap_same_matrixProduct)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
variable {A B C D X Y m u : PTm n}

open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalHorner (qmul_canonical)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

theorem flat_sides (hi : Γ ⊢[PRAAx] lt i (m*u)) :
    Γ ⊢[PRAAx] lt (quo i u) m ⋏ lt (rem i u) u := by
  have h : Γ ⊢[PRAAx] u ≐ succ (pred u) := by
    refine .orE (zero_or_succ u) ?_ Prf.hyp0
    exact .botE _ (lt_zero_absurd _
      (lt_congr (.eqRefl _) ((congrMul (.eqRefl m) Prf.hyp0).eqTrans (mul_zero m)) hi.wk))
  exact .andI (Division.quo_lt_of_lt_mul h (lt_congr (.eqRefl i) (mul_comm m u) hi))
    (div_mod_at h).andE₂

private theorem eq_or_ne_nat (a b : PTm n) :
    Γ ⊢[PRAAx] (a ≐ b) ⋎ neg (a ≐ b) := by
  refine .orE (lt_or_le a b) (.orI₂ (Common.ne_of_lt Prf.hyp0)) ?_
  exact .orE (lt_or_eq_of_le (Prf.hyp0 : le b a :: Γ ⊢[PRAAx] le b a))
    (.orI₂ (.impI (lt_irrefl _ _ (lt_congr (.eqRefl b) Prf.hyp0 Prf.hyp1))))
    (.orI₁ Prf.hyp0.eqSymm)

theorem flat_delta (i j : PTm n) (hx : Γ ⊢[PRAAx] lt x u) (hy : Γ ⊢[PRAAx] lt y u) :
    Γ ⊢[PRAAx] delta (u*i+x) (u*j+y) ≐ qmul (delta i j) (delta x y) := by
  ipra_cases (eq_or_ne_nat i j) as [e,n] with [hx,hy]
  · ipra_cases (eq_or_ne_nat x y) as [f,t] with [e,hx,hy]
    · exact (delta_equal _ _ (congrAdd (congrMul (.eqRefl _) e) f)).eqTrans
        ((qmul_congr (delta_equal _ _ e) (delta_equal _ _ f)).eqTrans
          (qmul_one_right _ qone_canonical)).eqSymm
    · exact (delta_unequal _ _ (.impI (.impE t.wk
        (euclid_unique Prf.hyp0 hx.wk hy.wk).andE₂))).eqTrans
        ((qmul_congr (.eqRefl _) (delta_unequal _ _ t)).eqTrans (qmul_zero_right _)).eqSymm
  · exact (delta_unequal _ _ (.impI (.impE n.wk
      (euclid_unique Prf.hyp0 hx.wk hy.wk).andE₁))).eqTrans
      ((qmul_congr (delta_unequal _ _ n) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

theorem tensor_id (m u : PTm n) :
    Γ ⊢[PRAAx] isKron (matId (m*u)) (matId m) (matId u) m m u u := by
  unfold isKron isKronRow
  ipra_enter [hi,hr,hj,hs] using [subst_matId,subst_cell,subst_qmul]
  exact (matId_at _ _ _ (flat_lt hi hr) (flat_lt hj hs)).eqTrans
    ((flat_delta _ _ hr hs).eqTrans
      (qmul_congr (matId_at _ _ _ hi hj) (matId_at _ _ _ hr hs)).eqSymm)

theorem tensor_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] isKron X A B m m u u)
    (ha : Γ ⊢[PRAAx] matIntegral p A m m) (hb : Γ ⊢[PRAAx] matIntegral p B u u) :
    Γ ⊢[PRAAx] matIntegral p X (m*u) (m*u) := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,h,ha,hb] using [subst_prime,subst_isKron,subst_matIntegral]
  have r := flat_sides hi
  have s := flat_sides hj
  exact qDivisible_congr _ _ (isKron_at h hi hj).eqSymm
    (qDivisible_congr_exp _ _ (add_zero zero) (qDivisible_qmul hp
      (matDivisible_at ha r.andE₁ s.andE₁) (matDivisible_at hb r.andE₂ s.andE₂)))

theorem tensor_canonical (h : Γ ⊢[PRAAx] isKron X A B m m u u) :
    Γ ⊢[PRAAx] canonicalCells X (m*u) (m*u) := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] with [h] using [subst_isKron]
  exact GaussianRationalHorner.canonical_congr (isKron_at h hi hj) (qmul_canonical _ _)

#print axioms tensor_id
#print axioms tensor_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
