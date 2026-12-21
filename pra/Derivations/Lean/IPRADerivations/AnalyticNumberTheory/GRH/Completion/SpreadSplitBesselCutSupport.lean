import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianInvariantCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageStable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageSquare

/-! # Support of the average on retained translations

Each local factor is zero outside its unipotent subgroup. Thus
all nonzero coefficients preserve any union of retained orbits. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorRank factorModulus factor_lt subst_factorRank)
open SpreadSplit.Dilation (slot)
open GaussianMatrixEnergy (retainedSupport)
open RationalAlgebra (multiply_congr)
open RationalCoordinateProjection (orthogonal_of_symmetric)
open RationalDivision (multiply_zero_left multiply_zero_right)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (identityMat)
open RationalMetricTraceInequalities (orthProjector)
open SpreadDualVolume (dimension upper subst_dimension)
open SpreadSingular (field subst_field factor_field)
open Rows (keep params subst_params pure_of_slot keep_of_pure)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f g : PTm n}

theorem axis_miss (side : Bool)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p (dimension r k) f))
    (miss : Γ ⊢[PRAAx] inst2 keep (factorRank side q p (dimension r k) f g)
      (params (factorModulus side q p) r k f) ≐ zero) :
    Γ ⊢[PRAAx] axisValue side true q p r k f zero g ≐ scalarZero := by
  let a := factorModulus side q p
  let i := factorRank side q p (dimension r k) f g
  have e := factor_field side hq hp
  have hi := factor_lt side hq.andE₁ hp.andE₁ hg
  ipra_cases lt_or_le (slot a r k f (Tuple.code a (dimension r k) f i))
    (pw a (upper r k*f)) as [hit,outside] with [e,hi,miss]
  · exact .botE _ ((keep_of_pure e.andE₁ (pure_of_slot e.andE₁ hit)).impE miss)
  exact (congrFst (rationalAt_miss e hi outside)).eqTrans RationalGaussianRealPart.real_zero

theorem average_support (f : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k)) :
    Γ ⊢[PRAAx] retainedSupport keep averageCoeff q p (dimension r k) f
      (averageData q p r k f) (params q r k f) (params p r k f) := by
  unfold retainedSupport
  ipra_enter [hg,nz] with [hq,hp] using [subst_field,subst_dimension,Simultaneous.subst_total,
    subst_factorRank,subst_inst2,subst_averageData,subst_params,subst_scalarZero]
  ipra_scope g sh Δ shifting [q,p,r,k,f]
  have e := averageCoeff_at (Γ := Δ) q' p' r' k' f' g
  refine .andI (.impI (nz.wk.impE ?_)) (.impI (nz.wk.impE ?_))
  · have h := axis_miss false hq.wk hp.wk hg.wk Prf.hyp0
    exact e.wk.eqTrans ((multiply_congr (.eqRefl _) ((multiply_congr h (.eqRefl _)).eqTrans
      (multiply_zero_left _))).eqTrans (multiply_zero_right _))
  have h := axis_miss true hq.wk hp.wk hg.wk Prf.hyp0
  exact e.wk.eqTrans ((multiply_congr (.eqRefl _) ((multiply_congr (.eqRefl _) h).eqTrans
    (multiply_zero_right _))).eqTrans (multiply_zero_right _))

theorem average_orthogonal
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    let N := Simultaneous.total q p (dimension r k) f
    Γ ⊢[PRAAx] orthProjector (identityMat N) (averageKernel q p r k f) N :=
  orthogonal_of_symmetric (average_idempotent hq hp hr hf) (average_symmetric f hq hp)

#print axioms axis_miss
#print axioms average_support
#print axioms average_orthogonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
