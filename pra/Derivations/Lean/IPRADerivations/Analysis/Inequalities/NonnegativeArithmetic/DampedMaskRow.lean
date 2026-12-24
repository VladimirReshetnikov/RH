import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedSumBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalMaskDifference

/-! # A masked row of a truncated product

The source contributes at size u when selected. Its product contributes
at size qu when the image is also present. A selected row with no
image must reach the cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (transitive)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_refl rationalEq_multiply_zero_right rationalEq_multiply_congr)
open RationalMask (pick)

theorem row.of_mask {M : PRAModel} {x : M.V} {P inside : Prop} {m V q u a b : PTm 1}
    (hu : le one u ∈ theory M x)
    (source : pick M x P b (damped m (pw two V) u))
    (image : pick M x (P ∧ inside) a (damped m (pw two V) (q*u)))
    (cut : P → ¬ inside → le (pw two (m*V)) (q*u) ∈ theory M x) :
    row M x m V q a (multiply (damped m (pw two V) q) b)
      (fraction one u) (damped m (pw two V) u) := by
  by_cases hp : P
  · refine .inr ⟨u,hu,?_,?_,?_,?_⟩
    · ipra_derive []
      exact rationalEq_refl _
    · ipra_derive []
      exact rationalEq_refl _
    · exact ipra_fact [e := source.1 hp] => rationalEq_multiply_congr (rationalEq_refl _) e
    · by_cases present : inside
      · exact .inl (image.1 ⟨hp,present⟩)
      · exact .inr ⟨cut hp present,image.2 fun h => present h.2⟩
  · refine .inl ⟨image.2 fun h => hp h.1,?_,?_,?_⟩
    · ipra_derive [e := source.2 hp]
      exact rationalEq_multiply_zero_right e
    · ipra_derive [hu]
      have h := damped_bounds m (pw two V) hu
      exact transitive h.andE₁ h.andE₂
    · exact ipra_fact [hu] => (damped_bounds m (pw two V) hu).andE₁

theorem damped_congr {n : ℕ} {Γ : List (Fm PTm n)} (m D : PTm n) {u v : PTm n}
    (h : Γ ⊢[PRAAx] u ≐ v) : Γ ⊢[PRAAx] damped m D u ≐ damped m D v := by
  ipra_congr (damped (var 0) (var 1) (var 2) : PTm 3) with [Prf.eqRefl m,Prf.eqRefl D,h]

#print axioms damped_congr
#print axioms row.of_mask

end LeanProofs.IPRA.Analysis.BinaryDamping
