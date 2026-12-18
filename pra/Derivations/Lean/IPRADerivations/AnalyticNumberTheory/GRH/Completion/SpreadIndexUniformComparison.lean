import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalCompression
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCanonical

/-! # A volume correction spread over both selected blocks

For each side multiply all k selected columns by a common
rational scalar and leave the auxiliary block unchanged. The
required volume factor is then the product of both k-th powers.
This works for any pair of original stacks. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 11600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (values_length)
open GaussianRationalHorner (evaluate)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose_lookup)
open RationalConstantMatrix (buffer)
open RationalDivision (reciprocal)
open RationalGaussianEmbedding (embed)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalPolynomialDiagonal (block amount compressedPrefix transpose_product blocks_multiply)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (scaledBuffer)
open TerminalCorrectedGram (Data)
open TerminalCrossStack (at_adjoint)
open TerminalIndexResidues (gram_actions)
open TerminalIndexSplit (leftChange rightChange rect subst_leftChange subst_rightChange
  paired changed left_tables right_tables table_determinants volume_of_product)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (sameRow refl compose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_left (P x d h k l : PTm n) :
    Γ ⊢[PRAAx] leftChange (pad P d h l) (right P (block x d k l) d h l)
      (d+d) h l (block x d k l) d := by
  unfold leftChange rect sameRow
  ipra_enter [hi,hj] using [RationalPolynomialDiagonal.subst_block]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((left_dot _ _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans ?_)
  refine (TerminalCrossPolynomial.congr (transpose_lookup _ _ _ _ _ hj hi)).eqTrans ?_
  exact (transpose_product _ _ _ _ _ hj hi).eqSymm.eqTrans (at_adjoint _ _ _ _ _ _ _ hi hj).eqSymm

variable (a : Data n) (x y k d : PTm n)

def uniformStack (a : Data n) (P x k d : PTm n) :=
  compressedPrefix a.modulus a.degree P (buffer x d) a.rowCount k a.columnCount a.entryDegree d

def uniformVolume :=
  Fm.all (evaluate (Syn.shift (scalarRows a.Z a.degree)) (var 0) ≐ embed (Syn.shift (amount x y k)))

private theorem block_volume (P Q : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hk : Γ ⊢[PRAAx] le k a.columnCount) (v : Γ ⊢[PRAAx] uniformVolume a x y k) :
    let l := a.columnCount
    let U := right P (block x d k l) d a.rowCount l
    let V := right Q (block y d k l) d a.rowCount l
    Γ ⊢[PRAAx] paired a.F (changed a U V).D (twisted a P Q d).D a.Z a.degree := by
  intro l U V
  let A := pad P d a.rowCount l
  let B := pad Q d a.rowCount l
  have left : Γ ⊢[PRAAx] leftChange A U a.entryDegree a.rowCount l (block x d k l) d := by
    ipra_rw [hw] using [subst_leftChange]
    exact block_left _ _ _ _ _ _
  have right : Γ ⊢[PRAAx] rightChange B V a.entryDegree a.rowCount l (block y d k l) d := by
    ipra_rw [hw] using [subst_rightChange]
    exact right_change _ _ _ _ _
  have h := table_determinants _ _ _ _ _ _ _ (left_tables A B U _ _ _ _ _ left)
  have e := table_determinants _ _ _ _ _ _ _ (right_tables U B V _ _ _ _ _ right)
  have f := blocks_multiply x y d d _ hk v
  exact volume_of_product (twisted a P Q d) U V (scalarRows a.Z a.degree)
    (pred a.degree) hm ((values_length _ _ _).eqTrans (Common.pos_of_one_le hm))
    (trace_residue a.F a.degree a.volume hm) (RationalMonicResidues.multiplies_pair h e f)

private theorem uniform_entry (P : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hd : Γ ⊢[PRAAx] le a.degree (succ d))
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) :
    let l := a.columnCount
    let T := right (shortened a P d) (block x d k l) d a.rowCount l
    Γ ⊢[PRAAx] TerminalIndexResidues.entries a.F a.degree
      (pad (uniformStack a P x k d) d a.rowCount l) T a.entryDegree a.rowCount l := by
  intro l T
  ipra_rw [hw] using [RationalMonicResidues.subst_entries]
  exact compressed_entries _ _ T _ _ _ _ hm hd (.eqRefl _)

theorem uniform_pair (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hk : Γ ⊢[PRAAx] le k a.columnCount) (v : Γ ⊢[PRAAx] uniformVolume a x y k) :
    let P := uniformStack a a.left x k d
    let Q := uniformStack a a.right y k d
    Γ ⊢[PRAAx] paired a.F (twisted a P Q d).D a.D a.Z a.degree := by
  intro P Q
  let l := a.columnCount
  let L := shortened a a.left d
  let R := shortened a a.right d
  let U := right L (block x d k l) d a.rowCount l
  let V := right R (block y d k l) d a.rowCount l
  have c := gram_actions a (pad P d a.rowCount l) (pad Q d a.rowCount l) U V hm
    (uniform_entry a x k d a.left hm hd hw) (uniform_entry a y k d a.right hm hd hw)
  have e := compressed_action a a.left a.right d hm hd hw
  have f := block_volume a x y k d L R hm hw hk v
  exact TerminalIndexedMatrix.trans c (TerminalIndexedMatrix.trans f
    (compose e (refl (action a.F a.Z a.degree) a.degree)))

theorem uniform_comparisons {c : PTm n} (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hk : Γ ⊢[PRAAx] le k a.columnCount) (v : Γ ⊢[PRAAx] uniformVolume a x y k)
    (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] comparisons a d (uniformStack a a.left x k d) (uniformStack a a.right y k d)
      (buffer c d) (scaledBuffer a.gamma a.degree (reciprocal c) d) :=
  .andI (uniform_pair a x y k d hm hd hw hk v) (gamma_split a d c hm hd hc)

#print axioms block_left
#print axioms uniform_pair
#print axioms uniform_comparisons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
