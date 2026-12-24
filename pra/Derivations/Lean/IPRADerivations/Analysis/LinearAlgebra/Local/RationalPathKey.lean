import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnKey
import IPRADerivations.Foundations.KeyDescentTermination

/-! # The compressed path reaches the seed index

The product of the norm bound H and H^d bounds the range of
the keys at all positive times. The index therefore reaches zero
within that many jumps, regardless of the initial time. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
set_option maxHeartbeats 760000
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_regular)
open RationalIntegralRepresentation (factor norm subst_norm)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalStarAlgebraTraceForm (regRep)
open LeanProofs.IPRA.Foundations.KeyDescent (subst_nextIndex index subst_index keyBound)
open RationalBlockAlgebraDeterminant (subst_isRatField)
open RationalColumnKey (key subst_key count subst_count)
open RationalDeterminantFamily (subst_boundedEntries)
open RationalIntegralBlocks (subst_integerBasis)
open RationalIntegralRepresentation (norm_nonzero subst_factor)
open RationalStarAlgebraTraceForm (subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a X : PTm n}

def label (E e d D a i : PTm n) :=
  let X := column (regRep E d a) d e i
  key X d (norm E d X) (pw (factor d D) d)

def limit (d D : PTm n) := count d (pw (factor d D) d)

def params (E e d D a : PTm n) := pairT (pairT E e) (pairT (pairT d D) a)

def labels : PTm 2 :=
  let p := fstT (var 1 : PTm 2)
  let q := sndT (var 1 : PTm 2)
  label (fstT p) (sndT p) (fstT (fstT q)) (sndT (fstT q)) (sndT q) (var 0)

ipra_subst label [subst_key,subst_norm,subst_column,subst_regRep,subst_factor]
ipra_subst limit [subst_count,subst_factor]
ipra_subst params [subst_pairT]

theorem labels_at (E e d D a i : PTm n) :
    Γ ⊢[PRAAx] inst2 labels i (params E e d D a) ≐ label E e d D a i := by
  ipra_eval [labels,params,subst_label]

theorem label_lt (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] lt (label E e d D a i) (limit d D) := by
  have pos := norm_nonzero field (column_spec i (integer_regular base ia) ie live).andE₂
  exact RationalColumnKey.key_lt _ _ pos (column_norm field base cap ia hd ie live hi)

theorem reaches_seed (I : PTm n) (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    Γ ⊢[PRAAx] index labels (limit d D) I (params E e d D a) ≐ zero := by
  apply LeanProofs.IPRA.Foundations.KeyDescent.terminal
  unfold keyBound
  ipra_enter [hi,_upper] with [field,base,cap,ia,hd,ie,live] using
    [subst_isRatField,subst_integerBasis,subst_boundedEntries,subst_integerRect,neg,subst_vecZero,
      subst_params,subst_limit,subst_inst2]
  exact lt_congr (labels_at _ _ _ _ _ _).eqSymm (.eqRefl _) (label_lt field base cap ia hd ie live hi)

#print axioms subst_label
#print axioms subst_limit
#print axioms subst_params
#print axioms labels_at
#print axioms label_lt
#print axioms reaches_seed

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
