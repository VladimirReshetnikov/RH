import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeExtend

/-! When the binary diagonal vanishes mod p^(m+2), the whole tensor has
the required split support at rank equal to the second factor's size. -/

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

open SpreadNeighborSplitWeak (middle supported model modelRow subst_supported)
open GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

theorem binary_index (hi : Γ ⊢[PRAAx] lt i (two*u)) :
    Γ ⊢[PRAAx] ((quo i u ≐ zero) ⋏ lt i u) ⋎ ((quo i u ≐ one) ⋏ middle u i) := by
  have b := flat_sides hi
  have h : Γ ⊢[PRAAx] u ≐ succ (pred u) := Common.pos_of_one_le
    (by ipra_le! with [b.andE₂])
  have e := (div_mod_at (x := i) h).andE₁
  ipra_rcases lt_two_cases b.andE₁ as z | o with [hi,e,b]
  · have r := e.eqTrans ((congrAdd ((congrMul (.eqRefl _) z).eqTrans (mul_zero _))
      (.eqRefl _)).eqTrans (zero_add _))
    exact .orI₁ (.andI z (lt_congr r.eqSymm (.eqRefl _) b.andE₂))
  · have r := e.eqTrans (congrAdd ((congrMul (.eqRefl _) o).eqTrans (show _ ⊢[PRAAx] u * one ≐ u from by ipra_ring)) (.eqRefl _))
    exact .orI₂ (.andI o (.andI (le_of_eq_add r) (lt_congr (.eqRefl _) (by ipra_ring) hi)))

theorem tensor_model {r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] isKron X A B two two u u)
    (z : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell A zero zero))
    (o : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell A one one))
    (b : Γ ⊢[PRAAx] matIntegral p B u u) :
    Γ ⊢[PRAAx] model p r u X (two*u) := by
  unfold model modelRow
  ipra_enter [hi,hj] with [hp,h,z,o,b]
    using [subst_prime,subst_isKron,subst_qDivisible,subst_matIntegral,subst_supported,subst_cell]
  have t := isKron_at h hi hj
  have v := matDivisible_at b (flat_sides hi).andE₂ (flat_sides hj).andE₂
  ipra_rcases binary_index hi as a | a with [hp,hj,z,o,t,v]
  · ipra_rcases binary_index hj as c | c with [hp,a,z,t,v]
    · have g := qDivisible_congr _ _ (cell_congr (.eqRefl _) a.andE₁ c.andE₁).eqSymm z
      exact .orI₂ (qDivisible_congr _ _ t.eqSymm
        (qDivisible_congr_exp _ _ (add_zero _) (qDivisible_qmul hp g v)))
    · exact .orI₁ (.orI₁ (.andI a.andE₂ c.andE₂))
  · ipra_rcases binary_index hj as c | c with [hp,a,o,t,v]
    · exact .orI₁ (.orI₂ (.orI₁ (.andI a.andE₂ c.andE₂)))
    · have g := qDivisible_congr _ _ (cell_congr (.eqRefl _) a.andE₁ c.andE₁).eqSymm o
      exact .orI₂ (qDivisible_congr _ _ t.eqSymm
        (qDivisible_congr_exp _ _ (add_zero _) (qDivisible_qmul hp g v)))

#print axioms tensor_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
