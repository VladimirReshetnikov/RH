import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestPlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricBasisChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedValuation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # The exact local cost of projection onto the test line

Changing generators shows that the Gram of the unscaled axis gives an
upper bound even when the chosen generator is nonintegral. Testing on
the second axis recovers the matching lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalTestPlane

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalFactorialIntegral (value_natCode)
open RationalLiftChainExchange (val_determinant_metricGram_right_factor)
open RationalLocalClearing (restrictionCost cost_of_gram)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalMetricPairing (testProduct gram_le_of_restriction)
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSectionAgreement (change_generators)
open RationalSingleBlock (single)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N u : PTm n}
  (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] nonzero u)

include hp hn in
theorem axis_value :
    let g := determinant (metricGram (metric N) axis (one+one) one) one
    Γ ⊢[PRAAx] nonzero g ⋏ ZT.eq (value p g) (ZT.ofNat (val p N)) := by
  have v := value_natCode p N hp hn
  have a := congr_value p _ _ hp v.andE₁ (axis_gram N)
  exact .andI a.andE₁ (ZT.derive ((ZT.toZ_eq a.andE₂).trans (ZT.toZ_eq v.andE₂)))

include hp hn hu in
theorem gram_value :
    let g := determinant (metricGram (metric N) (target u) (one+one) one) one
    Γ ⊢[PRAAx] nonzero g ⋏ ZT.eq (value p g)
      (ZT.ofNat two * value p u + ZT.ofNat (val p N)) := by
  have a := axis_value hp hn
  have b := congr_value p _ _ hp hu (det_single u)
  have g := val_determinant_metricGram_right_factor p _ _ _ _ _ hp b.andE₁ a.andE₁
  refine .andI g.andE₁ (ZT.derive ?_)
  rw [target, ZT.toZ_eq g.andE₂, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_eq b.andE₂, ZT.toZ_eq a.andE₂,
    ZT.toZ_add, ZT.toZ_mul]

include hp hu in
theorem pair_value (N : PTm n) :
    let t := testProduct (metric N) (target u) probe probe (one+one) one
    Γ ⊢[PRAAx] nonzero t ⋏ ZT.eq (value p t) (ZT.ofNat two * value p u) := by
  have a := congr_value p _ _ hp hu (probe_target N u)
  have b := congr_value p _ _ hp hu (target_probe N u)
  have t := value_multiply p _ _ hp a.andE₁ b.andE₁
  refine .andI t.andE₁ (ZT.derive ?_)
  rw [testProduct, ZT.toZ_eq t.andE₂, ZT.toZ_add, ZT.toZ_eq a.andE₂, ZT.toZ_eq b.andE₂]
  simp only [two, one, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one]
  ring

include hp hn hu

theorem cost_le (F : PTm n) :
    let P := metricProjector (metric N) (target u) (one+one) one
    Γ ⊢[PRAAx] le (restrictionCost p P F (one+one) (one+one) (one+one)) (val p N) := by
  have a := axis_value hp hn
  have b := congr_value p _ _ hp hu (det_single u)
  have e := change_generators a.andE₁ (gram_value hp hn hu).andE₁ b.andE₁
  have c := clearCost_congr_matEq p _ _ _ _ hp (matMul_congr_left
    (RationalLocalLattice.rowBasisSpan p F (one+one) (one+one)) (one+one) (one+one) (one+one) e)
  have iv := integral_axis N hp
  have l := cost_of_gram hp a.andE₁ F (le_refl _) iv.andE₁ iv.andE₂
  have z := PolynomialBisection.zle_congr rfl (ZT.toZ_eq a.andE₂) l
  exact le_congr ((add_zero _).eqTrans c) (add_zero _) z

theorem cost :
    let P := metricProjector (metric N) (target u) (one+one) one
    Γ ⊢[PRAAx] restrictionCost p P (identityMat (one+one)) (one+one) (one+one) (one+one) ≐
      val p N := by
  have g := gram_value hp hn hu
  have t := pair_value hp hu N
  have i := integral_probe N hp
  have l := gram_le_of_restriction hp g.andE₁ t.andE₁ (le_refl _)
    (matMul_id_left probe (one+one) one) i.andE₁ i.andE₂
  refine le_antisymm (cost_le hp hn hu _) ?_
  have lower : Γ ⊢[PRAAx] zle (ZT.ofNat (val p N))
      (ZT.ofNat (restrictionCost p (metricProjector (metric N) (target u) (one+one) one)
        (identityMat (one+one)) (one+one) (one+one) (one+one))) := by
    ipra_zle zsl l with ZT.toZ_eq g.andE₂ - ZT.toZ_eq t.andE₂
  exact le_congr (add_zero _) (add_zero _) lower

#print axioms gram_value
#print axioms pair_value
#print axioms cost

end LeanProofs.IPRA.Analysis.RationalTestPlane
