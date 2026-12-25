import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShiftedHeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPrecomposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianRowTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral

/-! # Transporting a Gaussian row test by a power of the action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open GaussianL1 (subst_norm1)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integer_mul integer_power)
open RationalMatrixAlgebra (matMul)
open RationalNegacyclic (integer_standard)
open RationalRowEvaluation (basis_error precompose precompose_defect)
open RationalStarAlgebraTraceForm (stdCol)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {U V S n i Q J B : PTm 1}

/-- Test a translated pair of rows using the original tests on the
shifted basis columns. The constants are independent of precision. -/
theorem GaussianRowTest.shift (b : GaussianRowTest M x p U V Q (J*Q) (Q*B))
    (t : PeriodicAction M x p S n) (hi : lt i n ∈ theory M x) :
    let W := power S p.d i
    let T := p.d * orbitHeightBound S p.d n
    GaussianRowTest M x p (matMul U W one p.d p.d) (matMul V W one p.d p.d) Q
      (two*J*T*Q) (Q*(two*B*T*T)) := by
  intro W T
  have iw := ipra_fact [h := t.integral] => integer_power i h
  have col (j : PTm 1) (hj : lt j p.d ∈ theory M x) :=
    ipra_fact [iw,hj] => integer_mul iw (integer_standard hj)
  have cost (j : PTm 1) (hj : lt j p.d ∈ theory M x) :=
    ipra_fact [hi,hj] => mul_le_mul_left p.d (shifted_height S hi hj)
  refine ⟨ipra_fact [u := b.realRow,iw] => integer_mul u iw,
    ipra_fact [v := b.imagRow,iw] => integer_mul v iw,?_,?_⟩
  · intro j hj
    have h := RationalRowEvaluation.basis_bound b.realRow b.imagRow b.bound (col j hj)
    ipra_derive [h,hj' := cost j hj]
    ipra_rw [precompose U V W p.d p.d (stdCol p.d j)] using [subst_norm1]
    refine le_trans h (le_congr (.eqRefl _) ?_ (mul_le_mul_left _ hj'))
    unfold T
    ipra_ring
  · intro j k hj hk
    have comm := ipra_fact [ord := t.source] => ord.andE₁.andE₁
    have base := ipra_fact [ord := t.source] => ord.andE₂.andE₁
    have h := basis_error comm base b.realRow b.imagRow b.error (col j hj) (col k hk)
    ipra_derive [comm,act := t.action,h,a := cost j hj,c := cost k hk]
    have prod := RationalCyclicProduct.power_product i (stdCol p.d j) (stdCol p.d k) comm act
    ipra_rw [precompose_defect Q U V prod] using [subst_norm1]
    apply Common.mul_cancel_le Common.one_le_two
    refine le_trans h (le_congr (.eqRefl _) ?_ (Common.mul_le_mul (mul_le_mul_left _ a) c))
    unfold T
    ipra_ring

#print axioms GaussianRowTest.shift

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
