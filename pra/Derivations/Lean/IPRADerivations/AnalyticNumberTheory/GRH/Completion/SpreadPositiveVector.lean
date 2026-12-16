import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingInteger
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedReference

/-! Read the column-major vector of a translate's row Gram matrix
from its integer panel. Each signed channel uses the same segment
of d columns, with no further denominator choices. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveVector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (represents represents_congr qmul_represents)
open GaussianRationalConjugation (point_represents)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRootAlgebra (equal_of_values re_mul im_mul)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open FiniteGramEnergy (entry)
open SpreadGramEntries (Coordinates channel dotCell product atIndex channel_at)
open SpreadGramExchange (row row_entry)
open SpreadProjectorGram (segment segment_at)
open LeanProofs.IPRA.Analysis.SpreadGaussianFold (sums accumulate)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadTranslatedTable (clears subst_clears at_cell panel panel_at)
open SpreadPairingFlat (slot)
open SpreadPositiveGram (interleave)
open SpreadPositiveType (vector)
open SpreadMatrixCompression (rowGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def terms (X : Coordinates) (imag : Bool) := segment (row (channel X false imag))

def data (L d g t x : PTm n) := pairT (g*d) (pairT t (pairT L x))

def payload (L d x : PTm n) := pairT d (pairT L x)

ipra_subst data
ipra_subst payload

private def part (X : Coordinates) (imag : Bool) : ZT 3 :=
  let d := fstT (var 2)
  (terms X imag).sum d (pairT (var 1*d) (pairT (var 0) (sndT (var 2))))

def component (X : Coordinates) (imag : Bool) : ZB3 :=
  ⟨(part X imag).pos,(part X imag).neg⟩

def columns (X : Coordinates) := interleave (component X false) (component X true)

theorem component_at (X : Coordinates) (imag : Bool) (L d g t x : PTm n) :
    ZT.toZ Γ (entry (component X imag) t g (payload L d x)) =
      ZT.toZ Γ ((terms X imag).sum d (data L d g t x)) := by
  change ZT.toZ Γ ((part X imag).subst ![t,g,payload L d x]) = _
  simp only [part,payload,data,ZB.sum,ZT.subst,subst_ap2,subst_pairT,PTm.subst_mul,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  apply ZT.toZ_eq
  unfold ZT.eq
  ipra_rw [fst_pair _ _,snd_pair _ _]

theorem term_at (X : Coordinates) (imag : Bool) (L d g t x j : PTm n) :
    ZT.toZ Γ ((terms X imag).val j (data L d g t x)) =
      ZT.toZ Γ (dotCell X false imag (rem t L) (quo t L) (g*d+j) x) := by
  unfold terms data
  rw [segment_at,row_entry,channel_at]

theorem term (X : Coordinates) (A L d g x R t j : PTm n)
    (a : Γ ⊢[PRAAx] clears X A L d g x R)
    (hR : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt (rem t L) L)
    (hk : Γ ⊢[PRAAx] lt (quo t L) L) (hj : Γ ⊢[PRAAx] lt j d) :
    let z := data L d g t x
    Γ ⊢[PRAAx] represents (inst2 scalarBody j (scalarData A (adjoint A L d) (rem t L) (quo t L)))
      (code ((terms X false).val j z) ((terms X true).val j z)) (R*R) := by
  intro z
  have left := at_cell _ _ _ _ _ _ _ _ _ a hi hj
  have right := point_represents _ _ _ hR (at_cell _ _ _ _ _ _ _ _ _ a hk hj)
  have e := (scalar_body_at A (adjoint A L d) (rem t L) (quo t L) j).eqTrans
    (qmul_congr (.eqRefl _) (adjoint_at A L d _ _ hk hj))
  refine represents_congr e.eqSymm ?_ (.eqRefl _) (qmul_represents _ _ _ _ _ _ hR hR left right)
  apply equal_of_values <;>
    simp only [z,re_mul,im_mul,re_conjugate,im_conjugate,eval_re_code,eval_im_code,
      term_at,dotCell,product,atIndex,Bool.false_eq_true,if_false,if_true,
      ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul] <;> ring

theorem row_at (X : Coordinates) (A L d g x R t : PTm n)
    (a : Γ ⊢[PRAAx] clears X A L d g x R)
    (hL : Γ ⊢[PRAAx] le one L) (hR : Γ ⊢[PRAAx] le one R) (ht : Γ ⊢[PRAAx] lt t (L*L)) :
    Γ ⊢[PRAAx] represents (slot (rowGram A L d) L t)
      (code (entry (component X false) t g (payload L d x))
        (entry (component X true) t g (payload L d x))) (R*R) := by
  have hi := (div_mod_at (x := t) (Common.pos_of_one_le hL)).andE₂
  have hk := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hL) ht
  let z := data L d g t x
  refine represents_congr (right_map_cell _ _ _ _ _ _ _ hi hk).eqSymm ?_ (.eqRefl _)
    (accumulate scalarBody (terms X false) (terms X true) d z z _
      _ (Common.one_le_mul _ _ hR hR) ?_)
  · apply equal_of_values <;> simp only [sums,z,eval_re_code,eval_im_code,component_at]
  · ipra_enter [hj] with [a,hR,hi,hk] using [z,subst_data,subst_clears,subst_adjoint,subst_scalarData]
    exact term X _ _ _ _ _ _ _ _ a hR hi hk hj

theorem vector_at (X : Coordinates) (T : PTm 3) (G L d g x y R : PTm n)
    (a : Γ ⊢[PRAAx] panel X T G L d x y R)
    (hL : Γ ⊢[PRAAx] le one L) (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] SpreadPairingFlat.clears (component X false) (component X true)
      (vector T L d g y) L g (payload L d x) (R*R) := by
  have e := panel_at _ _ _ _ _ _ _ _ _ a hg
  unfold SpreadPairingFlat.clears vector
  ipra_enter [ht] with [e,hL,hR] using [subst_payload,subst_clears,SpreadTranslatedTable.subst_translate]
  exact row_at X _ _ _ _ _ _ _ e hL hR ht

#print axioms vector_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveVector
