import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedTarget
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse

/-! # Optimal determinant budget for a restricted metric projection

The operator acts on the projected space, whose dimension can be
smaller than either the number of allowed inputs or the ambient
dimension. Smith reduction in its saturated coordinates realizes
the exact minimum determinant valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalIndependentColumns (metricLeft metric_right)
open RationalLiftCompression (full_of_gram)
open RationalLocalLattice (width_le rowBasisSpan rowBasisSpan_integral)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricProjector subst_metricProjector
  metricProjector_mul_V)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V F C Y m k d D : PTm n}

def projectedTarget (p H V F m k d : PTm n) :=
  restrictedTarget p (metricProjector H V m k) V F m m k d

ipra_subst projectedTarget [subst_restrictedTarget,subst_metricProjector]

variable (hp : Γ ⊢[PRAAx] prime p)
  (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))

include hp h

theorem projected_target_cost (F d : PTm n) :
    Γ ⊢[PRAAx] restrictionCost p (metricProjector H V m k) F m m d ≐
      clearCost p (projectedTarget p H V F m k d) k d :=
  target_cost F d hp (width_le (full_of_gram h)) (metric_right H V m k)

theorem optimal_target (F d : PTm n) :
    let A := projectedTarget p H V F m k d
    let T := rowClearMat p A k d
    Γ ⊢[PRAAx] integralRect p T k k ⋏ nonzero (determinant T k) ⋏
      integralRect p (matMul T A k k d) k d ⋏
      ZT.eq (value p (determinant T k))
        (ZT.ofNat (restrictionCost p (metricProjector H V m k) F m m d)) := by
  intro A T
  have det := rowClearMat_det_val p A k d hp
  refine .andI (rowClearMat_integral p A k d hp) (.andI det.andE₁
    (.andI (rowClearMat_clears p A k d hp) ?_))
  exact ZT.derive ((ZT.toZ_eq det.andE₂).trans (by
    simp only [A,ZT.toZ_ofNat,Q.sound (projected_target_cost hp h F d)]))

theorem cost_of_target
    (int : Γ ⊢[PRAAx] integralRect p C k k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant C k))
    (clear : Γ ⊢[PRAAx] integralRect p (matMul C (projectedTarget p H V F m k d) k k d) k d)
    (price : Γ ⊢[PRAAx] zle (value p (determinant C k)) (ZT.ofNat D)) :
    Γ ⊢[PRAAx] le (restrictionCost p (metricProjector H V m k) F m m d) D := by
  have lower := clearCost_le_det_val_of_left_integral p _ C k d hp int nz clear
  have le := PolynomialBisection.zle_trans lower price
  exact le_congr ((add_zero _).eqTrans (projected_target_cost hp h F d).eqSymm) (add_zero _) le

theorem cost_of_retraction
    (hf : Γ ⊢[PRAAx] le d m) (incl : Γ ⊢[PRAAx] matEq (matMul F Y m d k) V m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant C k))
    (clear : Γ ⊢[PRAAx] integralRect p (matMul C (projectedTarget p H V F m k d) k k d) k d)
    (price : Γ ⊢[PRAAx] zle (value p (determinant C k)) (ZT.ofNat D)) :
    Γ ⊢[PRAAx] le (restrictionCost p (metricProjector H V m k) F m m d) D := by
  have sec := target_section hp (full_of_gram h) hf incl (metricProjector_mul_V H V m k h)
  have lower := cost_of_left_section hp sec.andE₁ sec.andE₂ nz clear
  have le := PolynomialBisection.zle_trans lower price
  exact le_congr ((add_zero _).eqTrans (projected_target_cost hp h F d).eqSymm) (add_zero _) le

theorem cost_of_gram (F : PTm n)
    (hf : Γ ⊢[PRAAx] le d m)
    (iv : Γ ⊢[PRAAx] integralRect p V m k)
    (dual : Γ ⊢[PRAAx] integralRect p (matMul (transpose V m k) H k m m) k m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (restrictionCost p (metricProjector H V m k) F m m d))
      (value p (determinant (metricGram H V m k) k)) := by
  let G := metricGram H V m k
  let R := matMul (transpose V m k) H k m m
  let L := metricLeft H V m k
  let P := metricProjector H V m k
  have gram := integralRect_matMul p R V k m k hp dual iv
  have eq := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) G (ratInv G k) R k k k m))
    (matEq_trans (matMul_congr_left R k k m (ratInv_mul_right G k h)) (matMul_id_left R k m))
  have int := integralRect_congr_matEq p _ _ k m hp (wellFormedRect_matMul G L k k m) eq dual
  have budget := clearCost_le_det_val_of_left_integral p L G k m hp gram h int
  have limit := cost_integral_right p P _ m m d hp (rowBasisSpan_integral p F m d hp hf)
  have left := le_congr (clearCost_congr_matEq p _ _ _ _ hp (metric_right H V m k))
    (.eqRefl _) (cost_integral_left p V L m k m hp iv)
  unfold restrictionCost
  ipra_zle sl (le_trans limit left) + zsl budget

#print axioms projected_target_cost
#print axioms optimal_target
#print axioms cost_of_target
#print axioms cost_of_retraction
#print axioms cost_of_gram

end LeanProofs.IPRA.Analysis.RationalLocalClearing
