import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCutKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantMask
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDifferenceChain

/-! # Translation stability and support of a coordinate restriction

The weight is fixed by the retained translations. If the coefficient
vanishes off that set, the kernel has no entries joining points with
different weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (args permutation factorRank subst_factorRank permutes_ranks
  rightDifference rightDifference_lt rightDifference_read)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCoordinateProjection (fixed subst_fixed fixed_at fixed_commutes)
open RationalCyclicAction (commute_mul flip)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiberProjector (fibers rowSupport)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalProjectedEnergy.Regular (pointAction_at rightKernel subst_rightKernel rightKernel_at
  rightKernel_commutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {w c K : PTm 2} {q p d f z t x y W s g i j : PTm n}

def retainedWeights (K w : PTm 2) (q p d f t x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let u := args (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶ fixed w (permutation true) N (Syn.shift t) (pairT (var 0) u))

ipra_subst retainedWeights [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,
  Simultaneous.subst_args,subst_inst2,subst_factorRank,subst_fixed]

def retainedSupport (K c : PTm 2) (q p d f z x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 c (var 0) (Syn.shift z) ≐ scalarZero) ⟶
    neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⋏ neg (inst2 K (g true) (Syn.shift y) ≐ zero))

ipra_subst retainedSupport [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,
  subst_inst2,subst_factorRank,subst_rationalEq,subst_scalarZero]

theorem fixed_of_support (weights : Γ ⊢[PRAAx] retainedWeights K w q p d f t x y)
    (support : Γ ⊢[PRAAx] retainedSupport K c q p d f z x y)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p d f))
    (nz : Γ ⊢[PRAAx] neg (inst2 c g z ≐ scalarZero)) :
    Γ ⊢[PRAAx] fixed w (permutation true) (Simultaneous.total q p d f) t
      (pairT g (args q p d f)) := by
  have h : Γ ⊢[PRAAx] neg (inst2 K (factorRank false q p d f g) x ≐ zero) ⋏
      neg (inst2 K (factorRank true q p d f g) y ≐ zero) := by
    ipra_elim support at g with [hg,nz] using [retainedSupport,Simultaneous.subst_total,
      subst_inst2,subst_factorRank,subst_rationalEq,subst_scalarZero]
  ipra_elim weights at g with [hg,h.andE₁,h.andE₂] using [retainedWeights,Simultaneous.subst_total,
    Simultaneous.subst_args,subst_inst2,subst_factorRank,subst_fixed]

theorem cut_fibers (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (weights : Γ ⊢[PRAAx] retainedWeights K w q p d f t x y)
    (support : Γ ⊢[PRAAx] retainedSupport K c q p d f z x y) :
    let N := Simultaneous.total q p d f
    Γ ⊢[PRAAx] fibers w w (rightKernel c N (args q p d f) z) N N t t := by
  dsimp only [fibers,rowSupport]
  ipra_enter [hi,hj,miss] with [hq,hp,weights,support] using [Simultaneous.subst_total,
    Simultaneous.subst_args,subst_inst2,subst_rationalEq,subst_cell,subst_rightKernel,
    subst_scalarZero,subst_retainedWeights,subst_retainedSupport]
  ipra_scope [i,j] sh Δ shifting [q,p,d,f,z,t]
  let u := args q' p' d' f'
  let g := rightDifference i j u
  refine rationalEq_trans (rationalEq_of_eq (rightKernel_at _ u z' hi hj)) ?_
  ipra_cases eq_or_ne (inst2 c g z') scalarZero as [hit,ne] with [hi,hj,miss,hq,hp,weights,support]
  · exact rationalEq_of_eq hit
  have hg := rightDifference_lt hq hp hi hj
  have e := fixed_at (fixed_of_support weights support hg ne) hj
  exact .botE _ (miss.impE ((congrInst2 w (rightDifference_read hq hp hi hj).eqSymm
    (.eqRefl _)).eqTrans e))

theorem cutRange_stable (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] cutRange w c W s q p d f z t)
    (inv : Γ ⊢[PRAAx] retainedConjugates K c q p d f z x y)
    (weights : Γ ⊢[PRAAx] retainedWeights K w q p d f t x y) :
    Γ ⊢[PRAAx] stableTranslations K W s q p d f x y := by
  unfold stableTranslations
  ipra_enter [hg,hx,hy] with [hq,hp,h] using [Simultaneous.subst_total,Simultaneous.subst_args,
    subst_factorRank,subst_inst2,subst_stableColumns,subst_cutRange]
  have stable := ((inv.allOpen.wk.wk.wk.impE hg).impE hx).impE hy
  ipra_rw [pointAction_at] using [subst_stableColumns]
  have wt := ((weights.allOpen.wk.wk.wk.impE hg).impE hx).impE hy
  have mask := fixed_commutes (permutes_ranks hq hp hg).andE₂.andE₁ wt
  exact stable_of_range h (flip (commute_mul (flip (rightKernel_commutes hq hp hg stable)) (flip mask)))

#print axioms fixed_of_support
#print axioms cut_fibers
#print axioms cutRange_stable

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
