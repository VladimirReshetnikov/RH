import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntertwiningAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSupportedDefect

/-! # Sampling translated defects at arbitrary embedded rows

A row is tested by its location in the full group. The location
determines the translating matrix, the shift of the convolution
and the fiber of the error retained in the mass estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds embeds_at subst_embeds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args subst_total subst_args permutation permutes_ranks factor)
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData subst_defectData)
open RationalMatrixFamilies (equivariant subst_translates supportedOn subst_supportedOn)
open RationalMatrixTraceAndProjectors (subst_matSub)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry
  rectMetricAdjoint subst_rectMetricAdjoint intertwining_adjoint)
open RationalPermutationSum (subst_permutes)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool}
variable {U B F R c test rev : PTm 2} {q p d f G H A s m N i j J x y u t z w : PTm n}

def sampleRow (side : Bool) (U B test : PTm 2) (G H A m s N i x y u z : PTm n) :=
  let L := rectMetricAdjoint G H A m s
  let V := inst2 B i y
  inst2 test (inst2 (factor side) i u) z ≐ one ⋏ isMetricIsometry H V s ⋏
    matEq (matMul L (inst2 U i x) s m m) (matMul V L s s m) s m ⋏
    fiberCovariance B B (factor side) V s N i y y u u zero

ipra_subst sampleRow [subst_rectMetricAdjoint,subst_inst2,subst_isMetricIsometry,
  subst_matEq,subst_matMul,subst_fiberCovariance]

def sampleRows (side : Bool) (U B F test : PTm 2) (G H A m s J N x y u t z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ sampleRow side U B test
    (Syn.shift G) (Syn.shift H) (Syn.shift A) (Syn.shift m) (Syn.shift s) (Syn.shift N)
    (inst2 F (var 0) (Syn.shift t)) (Syn.shift x) (Syn.shift y) (Syn.shift u) (Syn.shift z))

ipra_subst sampleRows [Syn.shift_subst,Syn.subst_shift,subst_sampleRow]

theorem sampleRows_at (h : Γ ⊢[PRAAx] sampleRows side U B F test G H A m s J N x y u t z)
    (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] sampleRow side U B test G H A m s N (inst2 F j t) x y u z := by
  ipra_elim h at j with [hj] using [sampleRows,subst_sampleRow,subst_inst2]

theorem sampleRow_of_intertwining (side : Bool)
    (gn : Γ ⊢[PRAAx] nonzero (determinant G m)) (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (keep : Γ ⊢[PRAAx] inst2 test (inst2 (factor side) i u) z ≐ one)
    (iu : Γ ⊢[PRAAx] isMetricIsometry G (inst2 U i x) m)
    (ib : Γ ⊢[PRAAx] isMetricIsometry H (inst2 B i y) s)
    (inter : Γ ⊢[PRAAx] matEq (matMul (inst2 U i x) A m m s) (matMul A (inst2 B i y) m s s) m s)
    (cov : Γ ⊢[PRAAx] fiberCovariance B B (factor side) (inst2 B i y) s N i y y u u zero) :
    Γ ⊢[PRAAx] sampleRow side U B test G H A m s N i x y u z :=
  .andI keep (.andI ib (.andI (intertwining_adjoint gn hn iu ib inter) cov))

def sampledData (G H A m s x y u z : PTm n) :=
  cutData s u z (defectData (rectMetricAdjoint G H A m s) A s m x y)

ipra_subst sampledData [subst_cutData,subst_defectData,subst_rectMetricAdjoint]

theorem sample_reference (h : Γ ⊢[PRAAx] sampleRows side U B F test G H A m s J N x y u t z) :
    let X := cut side test (defectBody U B)
    let v := sampledData G H A m s x y u z
    Γ ⊢[PRAAx] referenceRows (moved F X) (moved F B) (moved F U) G H A m s J
      (pairT t v) (pairT t y) (pairT t x) := by
  dsimp only [referenceRows]
  ipra_enter [hj] with [h] using [subst_sampleRows,subst_sampledData,subst_inst2,subst_matEq,
    subst_matMul,subst_matSub,subst_sandwich,subst_gramOp]
  have r := sampleRows_at h hj
  ipra_rw [moved_at F (cut side test (defectBody U B)) _ _ _,moved_at F U _ _ _,moved_at F B _ _ _]
    using [subst_matEq,subst_matMul,subst_matSub,subst_sandwich]
  exact cut_reference side r.andE₁ r.andE₂.andE₂.andE₁

theorem sample_equivariant
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (support : Γ ⊢[PRAAx] supportedOn c (factor side) (total q p d f) w (args q p d f) zero)
    (indices : Γ ⊢[PRAAx] embeds F R J (total q p d f) t)
    (h : Γ ⊢[PRAAx] sampleRows side U B F test G H A m s J (total q p d f) x y (args q p d f) t z) :
    let N := total q p d f
    let u := args q p d f
    let X := cut side test (defectBody U B)
    let v := sampledData G H A m s x y u z
    let e := defectData (rectMetricAdjoint G H A m s) A s m x y
    Γ ⊢[PRAAx] equivariant X (defectBody U B) c (permutation false) (permutation true) (moved F B) F
      (centralKernel c N u w) H s N J v e w u (pairT t y) t := by
  dsimp only [equivariant]
  ipra_enter [hj] with [hq,hp,act,support,indices,h] using [subst_total,subst_args,subst_leftAction,
    subst_supportedOn,subst_embeds,subst_sampleRows,subst_inst2,subst_isMetricIsometry,subst_permutes,
    subst_translates,subst_centralKernel,subst_sampledData,subst_defectData,subst_rectMetricAdjoint]
  have hi := (embeds_at indices hj).andE₁
  have r := sampleRows_at h hj
  ipra_rw [moved_at F B _ _ _] using [subst_isMetricIsometry,subst_translates]
  exact .andI r.andE₂.andE₁ (.andI (permutes_ranks hq hp hi)
    (cut_translates side _ hq hp hi act support r.andE₁ r.andE₂.andE₂.andE₁ r.andE₂.andE₂.andE₂))

#print axioms sampleRow_of_intertwining
#print axioms sample_reference
#print axioms sample_equivariant

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
