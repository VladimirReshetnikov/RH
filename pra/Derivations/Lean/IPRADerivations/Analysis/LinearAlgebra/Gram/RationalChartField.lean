import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockHcat

/-! # The coordinate chart and its seed over a rational algebra

Both the chart and the selected columns have the same four row
blocks. The seed is the pullback of these columns through the chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_zero)
open RationalBlockPartitions (lower upper)
open RationalBlockTriangular (zeroMat)
open RationalBlockMatrices (vcatMat subst_vcatMat subst_hcatMat)
open RationalBlockRank (stack_field hcat_field)
open RationalBlockTriangular (subst_zeroMat)
open RationalMatrixAlgebra (subst_identityMat)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a g d h t : PTm n}

theorem four_rows_field {A B C D v : PTm n} (dim : Γ ⊢[PRAAx] d ≐ g+one+(t+t))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a g v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a one v h B)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a t v h C)
    (hd : Γ ⊢[PRAAx] isBlockAlgMat E a t v h D) :
    Γ ⊢[PRAAx] isBlockAlgMat E a d v h
      (vcatMat (vcatMat A B (g*h) h (v*h)) (vcatMat C D (t*h) (t*h) (v*h))
        (g*h+h) (t*h+t*h) (v*h)) := by
  have pos : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have hyp : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  have all := stack_field (stack_field ha hb) (stack_field hc hd)
  ipra_rw [one_mul h,pos,hyp,← dim] at all using [subst_isBlockAlgMat,subst_vcatMat]
  exact all

theorem chart_field (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ g+one+(t+t))
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a g d h x.pos)
    (hn : Γ ⊢[PRAAx] isBlockAlgMat E a one d h x.negPart)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a t d h x.constraint)
    (hd : Γ ⊢[PRAAx] isBlockAlgMat E a t d h x.dual) :
    Γ ⊢[PRAAx] isBlockAlgMat E a d d h (x.chart (g*h) h (d*h) (t*h)) :=
  four_rows_field dim hp hn hc hd

theorem seed_target_field (dim : Γ ⊢[PRAAx] d ≐ g+one+(t+t))
    (comm : Γ ⊢[PRAAx] isCommRatAlg E a h) :
    let r := t*h
    let p := g*h
    let w := r+h
    Γ ⊢[PRAAx] isBlockAlgMat E a d (t+one) h
      (vcatMat (vcatMat (zeroMat p w) (lower r h) p h w)
        (vcatMat (zeroMat r w) (upper r h) r r w) (p+h) (r+r) w) := by
  intro r p w
  have cols : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have last := hcat_field (isBlockAlgMat_zero E a one t h) (isBlockAlgMat_id E a one h comm.andE₁)
  have first := hcat_field (isBlockAlgMat_id E a t h comm.andE₁) (isBlockAlgMat_zero E a t one h)
  have sel := four_rows_field dim (isBlockAlgMat_zero E a g (t+one) h) last
    (isBlockAlgMat_zero E a t (t+one) h) first
  ipra_rw [one_mul h,cols] at sel using [subst_isBlockAlgMat,subst_vcatMat,subst_hcatMat,
    subst_zeroMat,subst_identityMat]
  exact sel

theorem seed_field (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ g+one+(t+t))
    (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a d d h (x.chart (g*h) h (d*h) (t*h)))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.chart (g*h) h (d*h) (t*h)) (d*h))) :
    Γ ⊢[PRAAx] isBlockAlgMat E a d (t+one) h (x.seed (g*h) h (d*h) (t*h)) :=
  pull_field comm block nz (seed_target_field dim comm)

#print axioms chart_field
#print axioms seed_target_field
#print axioms seed_field

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
