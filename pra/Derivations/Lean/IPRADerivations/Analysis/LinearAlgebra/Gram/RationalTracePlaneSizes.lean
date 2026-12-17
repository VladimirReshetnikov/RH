import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneProgram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceWidth
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceInclusionFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedSizes

/-! # Sizes of a trace-plane action with a shared last summand

The shared column can be given at the split width used by the
minor computation. Its transport to the graph determines the
vanishing term independently of the minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalDeterminantOrder (diagLe)
open RationalIntegralBlocks (integer_basis_trace)
open RationalIntegralPlane
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (inclusion)
open RationalPositiveDefiniteInverse (ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n}
  {P N s u h X V I M U V₀ w L₁ L₂ : PTm n}

theorem stable_sizes (m : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (act : Γ ⊢[PRAAx] p.action N h U)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (basisTraceGram p.E p.C h) h) (identityMat h) h) :
    let a := p.g*h
    let b := a+h
    (Γ ⊢[PRAAx] matEq (matMul U (inclusion a h) b b h)
      (matMul (inclusion a h) V₀ b h h) b h) →
    (Γ ⊢[PRAAx] (p.moving U N h).sizes h N zero m) := by
  intro a b stable
  have data := of_action hn field act
  have pos := metrics hn field
  have nz := symmetric_positive_nonzero _ _ pos.andE₁ pos.andE₂.andE₁
  refine (p.moving U N h).shared_sizes m hh data.andE₁ data.andE₂.andE₁ cap nz (V := V₀) ?_
  have dim : Γ ⊢[PRAAx] (p.g+one)*h ≐ b := by unfold b a; ipra_ring
  change Γ ⊢[PRAAx] matEq (matMul U (inclusion a h) ((p.g+one)*h) ((p.g+one)*h) h)
    (matMul (inclusion a h) V₀ ((p.g+one)*h) h h) ((p.g+one)*h) h
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact stable

theorem plane_sizes (m : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (field : Γ ⊢[PRAAx] p.fieldData h)
    (hn : Γ ⊢[PRAAx] le one N)
    (pos : Γ ⊢[PRAAx] le one p.g) (dim : Γ ⊢[PRAAx] u ≐ p.g+one+(s+s))
    (width : Γ ⊢[PRAAx] w ≐ s*h)
    (sim : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one one h P)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u h X) :
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g s h) u h
    let d := u*h
    let a := p.g*h
    let F := inclusions a h w
    let B := sourceColumns X a h w d
    let A := planeAction P N p.g s u h X V
    (Γ ⊢[PRAAx] diagLe (ratInv T h) (identityMat h) h) →
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram G X d d) G d d) →
    (Γ ⊢[PRAAx] planeBound P N T p.g s u h X V I M) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat L₁ (identityMat h) w h h) d (w+h) h)
      (matMul F (vcatMat L₂ V₀ w h h) d (w+h) h) d h) →
    (Γ ⊢[PRAAx] p.action N h A ⋏ (p.moving A N h).sizes h N zero m) := by
  intro T G d a F B A cap norm iso bound last
  have act := plane_action field hn pos dim sim lin norm iso bound
  refine .andI act (stable_sizes m hh hn field act cap (V₀ := V₀) ?_)
  unfold fieldData at field
  ipra_rcases field as ⟨alg,star,basis,ic,piv⟩
  have st := basisTraceGram_symmetric _ _ _ _ star
  have nt := symmetric_positive_nonzero T h st piv
  have map := plane_map alg.andE₁ pos dim st nt hn norm sim lin bound iso
  ipra_rcases lattice_data N alg.andE₁.andE₁ pos dim as ⟨_,ig,unit⟩
  have nz := trace_nonsingular (integer_basis_trace star ic basis) ig nt unit
  have rank : Γ ⊢[PRAAx] p.g ≐ monus p.g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have size : Γ ⊢[PRAAx] a ≐ monus p.g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have total : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(s*h+s*h) := by ipra_rw [dim]; ipra_ring
  have front := inclusion_frame P N size total
  let x := coordinates P N p.g s h
  have back := x.frame_pull front nz iso
  unfold B F at last
  ipra_rw [width] at last using [subst_matEq,subst_matMul,subst_vcatMat,subst_sourceColumns,subst_inclusions]
  exact x.shared_action (x.compose X a h d (s*h)) front back last map.andE₁.andE₂

#print axioms stable_sizes
#print axioms plane_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
