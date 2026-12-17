import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicColumnBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPool
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyImages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyInducedMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds

/-! # Testing lengths of translated cyclic candidates

Move the projection, translate, and measurement to the left of the
difference product. The resulting pullback on the input columns may be
singular. If translation preserves the measurement form, it suffices to
verify the tests once before translating. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalIndependentColumns (columnCap subst_columnCap cap_congr cap_metric_congr imageCaps
  gram_product isometries subst_isometries isometry_at translate_gram)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param translateBlockBody
  inst2_translateBlockBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def measured (R V P Z L m s : PTm n) :=
  matMul R (matMul V (matMul P Z m m s) m m s) L m s

def translatedTests (U : PTm 2) (J R P Z T W L N m s k f y a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let V := measured (Syn.shift R) (inst2 U (var 0) (Syn.shift y)) (Syn.shift P)
      (Syn.shift Z) (Syn.shift L) (Syn.shift m) (Syn.shift s)
    invariantFamily (Syn.shift J) V (Syn.shift T) (Syn.shift L) (Syn.shift s) (Syn.shift f) ⋏
    columnCap (metricGram (Syn.shift J) V (Syn.shift L) (Syn.shift s))
      (Syn.shift W) (Syn.shift s) (Syn.shift k) (Syn.shift a))

ipra_subst measured [subst_matMul]
ipra_subst translatedTests [Syn.shift_subst,Syn.subst_shift]

theorem translated_at {U : PTm 2} {J R P Z T W L N m s k f y a g : PTm n}
    (tests : Γ ⊢[PRAAx] translatedTests U J R P Z T W L N m s k f y a)
    (hg : Γ ⊢[PRAAx] lt g N) :
    let V := measured R (inst2 U g y) P Z L m s
    Γ ⊢[PRAAx] invariantFamily J V T L s f ⋏ columnCap (metricGram J V L s) W s k a := by
  ipra_elim tests at g with [hg] using [translatedTests,subst_measured,subst_inst2,
    subst_invariantFamily,subst_metricGram,subst_columnCap]

theorem measured_candidates (R V P Z T W L m s k f : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (measured R V P Z L m s) (matMul (product T s f) W s s k) L s k)
      (matMul R (matMul V (matMul (candidates P Z T m s f) W m s k) m m k) L m k) L k := by
  let D := product T s f
  refine matEq_trans (matMul_assoc R _ _ L m s k) (matMul_congr_right R L m k ?_)
  refine matEq_trans (matMul_assoc V _ _ m m s k) (matMul_congr_right V m m k ?_)
  exact matEq_trans (matEq_symm (matMul_assoc (matMul P Z m m s) D W m s s k))
    (matMul_congr_left W m s k (matMul_assoc P Z D m m s s))

theorem translated_image_caps (G : PTm n) {U : PTm 2} {J R P Z T W L N m s k f y a : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric J L) (piv : Γ ⊢[PRAAx] positivePivots J L)
    (e : Γ ⊢[PRAAx] commuting T s f)
    (tests : Γ ⊢[PRAAx] translatedTests U J R P Z T W L N m s k f y a) :
    Γ ⊢[PRAAx] imageCaps (translateBlockBody U) J R L N m k
      (greedy199Param G zero (matMul (candidates P Z T m s f) W m s k) m k y) (bound a f) := by
  unfold imageCaps candidates
  ipra_enter [hg] with [sym,piv,e,tests] using [subst_symmetric,subst_positivePivots,
    subst_commuting,subst_translatedTests,subst_columnCap,subst_matMul,subst_inst2,
    subst_greedy199Param,subst_product,subst_bound]
  ipra_scope g sh Δ shifting [R,P,Z,T,W,L,m,s,k,f,y]
  ipra_rw [inst2_translateBlockBody] using [subst_columnCap,subst_matMul]
  have h := translated_at tests hg
  exact cap_congr (measured_candidates R' (inst2 U g y') P' Z' T' W' L' m' s' k' f')
    (product_column_bound sym piv e h.andE₁ h.andE₂)

theorem invariantFamily_congr {J A B T L s f : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (metricGram J A L s) (metricGram J B L s) s s)
    (h : Γ ⊢[PRAAx] invariantFamily J A T L s f) :
    Γ ⊢[PRAAx] invariantFamily J B T L s f := by
  unfold invariantFamily
  ipra_enter [hj] with [eq,h] using
    [subst_matEq,subst_metricGram,subst_invariantFamily,subst_preserves,subst_entry]
  exact matEq_trans (metricGram_congr_matEq (matEq_symm eq) (matEq_refl _ _ _))
    (matEq_trans (invariant_at h hj) eq)

theorem translatedTests_of_isometries {U : PTm 2} {J R P Z T W L N m s k f y a : PTm n}
    (iso : Γ ⊢[PRAAx] isometries U (metricGram J R L m) N m y)
    (inv : Γ ⊢[PRAAx] invariantFamily J (matMul R (matMul P Z m m s) L m s) T L s f)
    (cap : Γ ⊢[PRAAx] columnCap (metricGram J (matMul R (matMul P Z m m s) L m s) L s) W s k a) :
    Γ ⊢[PRAAx] translatedTests U J R P Z T W L N m s k f y a := by
  unfold translatedTests
  ipra_enter [hg] with [iso,inv,cap] using [subst_isometries,subst_invariantFamily,
    subst_columnCap,subst_metricGram,subst_matMul,subst_measured,subst_inst2]
  ipra_scope g sh Δ shifting [J,R,P,Z,L,m,s,y]
  let X := matMul P' Z' m' m' s'
  let V := inst2 U g y'
  have eq := matEq_trans (gram_product J' R' (matMul V X m' m' s') L' m' s')
    (matEq_trans (translate_gram _ V X m' s' (isometry_at iso hg))
      (matEq_symm (gram_product J' R' X L' m' s')))
  exact .andI (invariantFamily_congr (matEq_symm eq) inv) (cap_metric_congr (matEq_symm eq) cap)

#print axioms translated_image_caps
#print axioms translatedTests_of_isometries

end LeanProofs.IPRA.Analysis.RationalCyclicAction
