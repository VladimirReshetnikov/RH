import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianInvariantCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedEntries
import IPRADerivations.Combinatorics.WeightedTests.MatrixSampleOrigins

/-! # The repeated blocks of a supported right kernel

The block at the identity supplies every diagonal block of the kernel
in coset coordinates. If the sample test contains the support of the
coefficient, distinct cosets have zero entries between them. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds_at)
open LeanProofs.IPRA.Foundations
open BoundedClasses (uniform subst_uniform point subst_point point_spec index_eq rep_spec pack pack_pair)
open Simultaneous (args factorRank subst_factorRank rightDifference
  rightDifference_lt)
open Simultaneous.Samples (data subst_data size subst_size length subst_length relation place slot origin
  origin_at origin_embedding same_difference both relate)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCoordinateProjection (restriction subst_restriction restriction_at repeatedEntries
  repeatedFrom repeatedPair repeatedRow repeatedCell subst_repeatedCell)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalProjectedEnergy.Regular (rightKernel subst_rightKernel rightKernel_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K c : PTm 2} {q p d f x y a b i j R v : PTm n}

def sampleBlock (K c : PTm 2) (q p d f x y v : PTm n) :=
  let N := Simultaneous.total q p d f
  restriction (origin (place K)) (rightKernel c N (args q p d f) v)
    (length K q p d f x y) N (data q p d f x y)

ipra_subst sampleBlock [subst_restriction,subst_rightKernel,Simultaneous.subst_total,Simultaneous.subst_args,subst_length,subst_data]

theorem sampleBlock_at (c : PTm 2) (v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y)) (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (ha : Γ ⊢[PRAAx] lt a (length K q p d f x y)) (hb : Γ ⊢[PRAAx] lt b (length K q p d f x y)) :
    let z := data q p d f x y
    let g := rightDifference (inst3 (place K) a i z) (inst3 (place K) b i z) (args q p d f)
    Γ ⊢[PRAAx] rationalEq (inst2 c g v) (cell (sampleBlock K c q p d f x y v) a b) := by
  dsimp only
  have e := origin_embedding x hq hp pos
  refine rationalEq_trans (rationalEq_of_eq (congrInst2 c (same_difference hq hp pos hi ha hb)
    (.eqRefl v))) (rationalEq_symm (rationalEq_trans (restriction_at _ e ha hb) (rationalEq_of_eq ?_)))
  have z := rightKernel_at c (args q p d f) v (embeds_at e ha).andE₁ (embeds_at e hb).andE₁
  ipra_rw [origin_at,origin_at] at z using [subst_cell,Simultaneous.subst_rightDifference,subst_inst2]
  ipra_rw [origin_at,origin_at] using [subst_cell]
  exact z

theorem relation_of_support (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (support : Γ ⊢[PRAAx] retainedSupport K c q p d f v x y)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f)) (hj : Γ ⊢[PRAAx] lt j (Simultaneous.total q p d f))
    (nz : Γ ⊢[PRAAx] neg (inst2 c (rightDifference i j (args q p d f)) v ≐ scalarZero)) :
    Γ ⊢[PRAAx] inst3 (relation K) i j (data q p d f x y) ≐ zero := by
  have hg := rightDifference_lt hq hp hi hj
  apply relate
  unfold both
  ipra_elim support at (rightDifference i j (args q p d f)) with [hg,nz] using
    [retainedSupport,Simultaneous.subst_total,subst_inst2,subst_factorRank,subst_scalarZero,
     Simultaneous.factorRank]

theorem sample_cell (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y))
    (u : Γ ⊢[PRAAx] uniform (relation K) (place K) (slot K) (Simultaneous.total q p d f)
      (length K q p d f x y) (data q p d f x y))
    (hr : Γ ⊢[PRAAx] le R (BoundedClasses.size (relation K) (Simultaneous.total q p d f)
      (data q p d f x y)))
    (support : Γ ⊢[PRAAx] retainedSupport K c q p d f v x y)
    (ha : Γ ⊢[PRAAx] lt a (length K q p d f x y)) (hb : Γ ⊢[PRAAx] lt b (length K q p d f x y))
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    let N := Simultaneous.total q p d f
    let t := BoundedClasses.data N R (data q p d f x y)
    Γ ⊢[PRAAx] repeatedCell (pack (relation K) (place K)) (rightKernel c N (args q p d f) v)
      (sampleBlock K c q p d f x y v) R t a b i j := by
  intro N t
  let z := data q p d f x y
  let E := relation K
  let A := place K
  let X := point E A N z a i
  let Y := point E A N z b j
  have h1 := lt_of_lt_of_le hi hr
  have h2 := lt_of_lt_of_le hj hr
  have lx := point_spec u ha h1
  have ly := point_spec u hb h2
  have e := rightKernel_at c (args q p d f) v lx.andE₁ ly.andE₁
  have read := (RationalMatrixAlgebra.cell_congr (.eqRefl (rightKernel c N (args q p d f) v))
    (pack_pair E A N z a hi) (pack_pair E A N z b hj)).eqTrans e
  refine .andI ?_ ?_
  · ipra_enter [eq] with [hq,hp,pos,h1,ha,hb,read]
    refine rationalEq_trans (rationalEq_of_eq read) ?_
    ipra_rw [eq.eqSymm] using [subst_rationalEq,subst_inst2,Simultaneous.subst_rightDifference,subst_point]
    exact sampleBlock_at c v hq hp pos (rep_spec h1).andE₁ ha hb
  ipra_enter [ne] with [hq,hp,support,u,lx,ly,read]
  refine rationalEq_trans (rationalEq_of_eq read) ?_
  ipra_cases eq_or_ne (inst2 c (rightDifference X Y (args q p d f)) v) scalarZero
    as [hit,nz] with [hq,hp,support,u,lx,ly,ne]
  · exact rationalEq_of_eq hit
  have rel := relation_of_support hq hp support lx.andE₁ ly.andE₁ nz
  have ix := index_eq u.andE₁ lx.andE₁ ly.andE₁ rel
  exact .botE _ (ne.impE (lx.andE₂.andE₁.eqSymm.eqTrans (ix.eqTrans ly.andE₂.andE₁)))

theorem repeated_samples (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y))
    (u : Γ ⊢[PRAAx] uniform (relation K) (place K) (slot K) (Simultaneous.total q p d f)
      (length K q p d f x y) (data q p d f x y))
    (hr : Γ ⊢[PRAAx] le R (BoundedClasses.size (relation K) (Simultaneous.total q p d f)
      (data q p d f x y)))
    (support : Γ ⊢[PRAAx] retainedSupport K c q p d f v x y) :
    let N := Simultaneous.total q p d f
    let t := BoundedClasses.data N R (data q p d f x y)
    Γ ⊢[PRAAx] repeatedEntries (pack (relation K) (place K)) (rightKernel c N (args q p d f) v)
      (sampleBlock K c q p d f x y v) (length K q p d f x y) R t := by
  dsimp only [repeatedEntries,repeatedFrom,repeatedPair,repeatedRow]
  ipra_enter [ha,hb,hi,hj] with [hq,hp,pos,u,hr,support] using [subst_repeatedCell,
    subst_sampleBlock,subst_rightKernel,subst_length,subst_data,Simultaneous.Samples.subst_size,subst_uniform,
    Simultaneous.subst_total,Simultaneous.subst_args,BoundedClasses.subst_size,
    BoundedClasses.subst_data,subst_retainedSupport]
  exact sample_cell hq hp pos u hr support ha hb hi hj

#print axioms repeated_samples

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
