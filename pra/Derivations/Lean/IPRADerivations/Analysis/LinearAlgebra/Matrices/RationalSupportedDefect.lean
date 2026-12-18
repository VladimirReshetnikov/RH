import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSupportedTranslation

/-! # Restrict the matrix defect to a union of factor fibers

Let E(t) be the difference L U(t) A − B(t). At a row i satisfying
L U(i) = B(i) L, the multiplication laws give E(it) = B(i) E(t).
When the coefficient is supported on the identity fiber, it suffices
to keep those fibers which contain tested rows. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args subst_total subst_args permutation factor)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData defect_at subst_defectData)
open RationalMatrixFamilies (kept arguments subst_arguments kept_hit kept_miss supportedOn translates)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_congr_matEq)
open RationalMetricTraceInequalities (rectMetricAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U B E c tag test rev : PTm 2} {q p d f G H L A s m N i t x y u e z a w V : PTm n}

def gate (side : Bool) (test : PTm 2) : PTm 2 :=
  inst2 test (inst2 (factor side) (var 0) (fstT (var 1))) (sndT (var 1))

def cut (side : Bool) (test E : PTm 2) := kept (gate side test) E
def cutData (s u z e : PTm n) := arguments one s (pairT u z) e

ipra_subst cutData [subst_arguments]

theorem gate_at (side : Bool) (test : PTm 2) (i u z : PTm n) :
    Γ ⊢[PRAAx] inst2 (gate side test) i (pairT u z) ≐
      inst2 test (inst2 (factor side) i u) z := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT u z] (gate side test) ≐ _
  simp only [gate,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2]

theorem cut_hit (side : Bool) (E : PTm 2) (s e : PTm n)
    (hit : Γ ⊢[PRAAx] inst2 test (inst2 (factor side) i u) z ≐ one) :
    Γ ⊢[PRAAx] inst2 (cut side test E) i (cutData s u z e) ≐ inst2 E i e :=
  kept_hit E s e ((gate_at side test i u z).eqTrans hit)

theorem cut_miss (side : Bool) (E : PTm 2) (s e : PTm n)
    (miss : Γ ⊢[PRAAx] neg (inst2 test (inst2 (factor side) i u) z ≐ one)) :
    Γ ⊢[PRAAx] inst2 (cut side test E) i (cutData s u z e) ≐ RationalBlockTriangular.zeroMat s s :=
  kept_miss E s e (.impI (miss.wk.impE ((gate_at side test i u z).eqSymm.eqTrans Prf.hyp0)))

theorem cut_covariance (side : Bool)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (keep : Γ ⊢[PRAAx] inst2 test (inst2 (factor side) i (args q p d f)) z ≐ one)
    (cov : Γ ⊢[PRAAx] fiberCovariance E E (factor side) V s (total q p d f) i e e
      (args q p d f) (args q p d f) zero) :
    let u := args q p d f
    Γ ⊢[PRAAx] fiberCovariance (cut side test E) E (factor side) V s (total q p d f) i
      (cutData s u z e) e u u zero := by
  dsimp only [fiberCovariance]
  ipra_enter [ht,hit] with [hq,hp,hi,keep,cov] using [subst_total,subst_args,subst_fiberCovariance,
    subst_inst2,subst_matEq,subst_matMul,subst_cutData]
  have eq := (congrInst2 test (factor_fixed side hq hp hi ht hit) (.eqRefl _)).eqTrans keep
  exact matEq_trans (matEq_of_eq (cut_hit side E _ _ eq)) (fiberCovariance_at cov ht hit)

theorem defect_covariance (A : PTm n)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev N m x u)
    (hi : Γ ⊢[PRAAx] lt i N)
    (left : Γ ⊢[PRAAx] matEq (matMul L (inst2 U i x) s m m) (matMul V L s s m) s m)
    (cov : Γ ⊢[PRAAx] fiberCovariance B B tag V s N i y y u z a) :
    let e := defectData L A s m x y
    Γ ⊢[PRAAx] fiberCovariance (defectBody U B) (defectBody U B) tag V s N i e e u z a := by
  dsimp only [fiberCovariance]
  ipra_enter [ht,hit] with [act,hi,left,cov] using [subst_leftAction,subst_fiberCovariance,
    subst_matEq,subst_inst2,subst_matMul,subst_defectData]
  refine matEq_trans (matEq_of_eq (defect_at _ _ _ _ _ _ _ _ _)) ?_
  refine matEq_trans ?_ (matMul_congr_right _ _ _ _
    (matEq_of_eq (defect_at _ _ _ _ _ _ _ _ _).eqSymm))
  refine matEq_trans ?_ (matEq_symm (matMul_sub_right _ _ _ _ _ _))
  refine matSub_congr_matEq ?_ (fiberCovariance_at cov ht hit)
  refine matEq_trans ?_ (matMul_assoc _ _ _ _ _ _ _)
  apply matMul_congr_left
  refine matEq_trans (matMul_congr_right _ _ _ _ (action_mul act hi ht)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ left) (matMul_assoc _ _ _ _ _ _ _))

theorem cut_translates (side : Bool) (A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (support : Γ ⊢[PRAAx] supportedOn c (factor side) (total q p d f) w (args q p d f) zero)
    (keep : Γ ⊢[PRAAx] inst2 test (inst2 (factor side) i (args q p d f)) z ≐ one)
    (left : Γ ⊢[PRAAx] matEq (matMul L (inst2 U i x) s m m) (matMul V L s s m) s m)
    (cov : Γ ⊢[PRAAx] fiberCovariance B B (factor side) V s (total q p d f) i y y
      (args q p d f) (args q p d f) zero) :
    let N := total q p d f
    let u := args q p d f
    let E := defectBody U B
    let e := defectData L A s m x y
    Γ ⊢[PRAAx] translates (cut side test E) E c (permutation false) (centralKernel c N u w)
      V s N i (cutData s u z e) e w u :=
  translates_of_fiber hq hp hi support
    (cut_covariance side hq hp hi keep (defect_covariance A act hi left cov))

theorem cut_reference (side : Bool)
    (keep : Γ ⊢[PRAAx] inst2 test (inst2 (factor side) i u) z ≐ one)
    (left : let L := rectMetricAdjoint G H A m s
      Γ ⊢[PRAAx] matEq (matMul L (inst2 U i x) s m m) (matMul (inst2 B i y) L s s m) s m) :
    let e := defectData (rectMetricAdjoint G H A m s) A s m x y
    let D := sandwich G H A (inst2 U i x) m s
    let V := inst2 B i y
    Γ ⊢[PRAAx] matEq (inst2 (cut side test (defectBody U B)) i (cutData s u z e))
      (matSub D V s s) s s ⋏ matEq D (matMul V (gramOp G H A m s) s s s) s s :=
  .andI (matEq_of_eq ((cut_hit side _ _ _ keep).eqTrans (defect_at _ _ _ _ _ _ _ _ _)))
    (matEq_trans (matMul_congr_left _ _ _ _ left) (matMul_assoc _ _ _ _ _ _ _))

#print axioms cut_covariance
#print axioms defect_covariance
#print axioms cut_translates
#print axioms cut_reference

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
