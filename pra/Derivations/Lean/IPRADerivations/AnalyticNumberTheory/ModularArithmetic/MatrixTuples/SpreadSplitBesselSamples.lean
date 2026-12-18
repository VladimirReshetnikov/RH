import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBlockIndex
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFixed
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSamples

/-! # Bessel samples in the two simultaneous split factors

Use the block order with the central chain coordinate at r and
the extra k coordinates immediately after it. Allow the strict
upper blocks and the full extra square in the middle. All other
entries agree with the identity. Since the ambient ranks already
encode invertible tuples, the extra square is invertible as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot (digit)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open Simultaneous (args total factor pairRank)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)
open SpreadKrylov (cut cut_before cut_after subst_cut)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f i j l g : PTm n}

def extra (r k i : PTm n) := cut i (succ r) zero (cut i (rightStart r k) one zero)
def locked (r k i j : PTm n) :=
  eqb (blockIndex r k i j) (upper r k) * monus one (extra r k i * extra r k j)

ipra_subst extra [subst_cut,subst_rightStart]
ipra_subst locked [subst_eqb,subst_blockIndex,subst_upper,subst_extra]

def mask : PTm 3 := locked (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

theorem mask_at (r k i j : PTm n) :
    Γ ⊢[PRAAx] inst3 mask i j (pairT r k) ≐ locked r k i j := by
  ipra_eval [mask,subst_locked]

theorem extra_inside (a : Γ ⊢[PRAAx] lt r i) (b : Γ ⊢[PRAAx] lt i (rightStart r k)) :
    Γ ⊢[PRAAx] extra r k i ≐ one :=
  (cut_after _ _ a).eqTrans (cut_before _ _ b)

theorem extra_outside (h : Γ ⊢[PRAAx] le i r ⋎ le (rightStart r k) i) :
    Γ ⊢[PRAAx] extra r k i ≐ zero := by
  ipra_cases h as [early,late]
  · exact cut_before _ _ (by ipra_le! with [early])
  ipra_cases (lt_or_le i (succ r)) as [before,after] with [late]
  · exact cut_before _ _ before
  · exact (cut_after _ _ after).eqTrans (cut_after _ _ late)

theorem free_upper (h : Γ ⊢[PRAAx] neg (blockIndex r k i j ≐ upper r k)) :
    Γ ⊢[PRAAx] locked r k i j ≐ zero :=
  (congrMul (eqb_of_ne h) (.eqRefl _)).eqTrans (zero_mul _)

theorem free_middle (a : Γ ⊢[PRAAx] lt r i) (b : Γ ⊢[PRAAx] lt i (rightStart r k))
    (c : Γ ⊢[PRAAx] lt r j) (d : Γ ⊢[PRAAx] lt j (rightStart r k)) :
    Γ ⊢[PRAAx] locked r k i j ≐ zero := by
  unfold locked
  ipra_rw [extra_inside a b,extra_inside c d,one_mul,monus_self,mul_zero]

theorem locked_at (h : Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k)
    (e : Γ ⊢[PRAAx] (extra r k i * extra r k j) ≐ zero) :
    Γ ⊢[PRAAx] locked r k i j ≐ one := by
  unfold locked
  ipra_rw [eqb_of_eq h,e,monus_zero,one_mul]

def keep : PTm 2 := Tuple.Fixed.filter mask
def test : PTm 2 := sgB keep
def locate : PTm 2 := Simultaneous.Samples.locate keep
def decode : PTm 2 := Simultaneous.Samples.decode keep
def params (q r k f : PTm n) := Tuple.Fixed.params q (dimension r k) f (pairT r k)
def size (q r k f : PTm n) := Simultaneous.Samples.size keep q (dimension r k) f (params q r k f)
def data (q p r k f : PTm n) :=
  Simultaneous.Samples.data q p (dimension r k) f (params q r k f) (params p r k f)

ipra_subst params [Tuple.Fixed.subst_params,subst_dimension]
ipra_subst size [Simultaneous.Samples.subst_size,subst_dimension,subst_params]
ipra_subst data [Simultaneous.Samples.subst_data,subst_dimension,subst_params]

theorem keep_zero (r k f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] neg (inst2 keep zero (params q r k f) ≐ zero) :=
  Tuple.Fixed.filter_zero mask _ _ _ hq

theorem size_pos (r k f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] le one (size q r k f) :=
  Simultaneous.Samples.size_pos _ _ hq (keep_zero r k f hq)

theorem embedding (r k f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] embeds locate decode (size q r k f * size p r k f)
      (Simultaneous.total q p (dimension r k) f) (data q p r k f) :=
  Simultaneous.Samples.embedding _ hq hp (size_pos r k f hp)

theorem retained (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (size q r k f * size p r k f)) :
    let z := inst2 locate g (data q p r k f)
    Γ ⊢[PRAAx] inst2 test (inst2 (factor side) z (args q p (dimension r k) f))
      (params (Simultaneous.factorModulus side q p) r k f) ≐ one := by
  cases side
  · exact Simultaneous.Samples.retained false hq hp (size_pos r k f hp) hg
  · exact Simultaneous.Samples.retained true hq hp (size_pos r k f hp) hg

theorem covers (hi : Γ ⊢[PRAAx] lt i (Tuple.total q (dimension r k) f))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p (dimension r k) f))
    (hx : Γ ⊢[PRAAx] neg (inst2 keep i (params q r k f) ≐ zero))
    (hy : Γ ⊢[PRAAx] neg (inst2 keep j (params p r k f) ≐ zero)) :
    let z := Simultaneous.Samples.position keep (params q r k f) (params p r k f) i j (size p r k f)
    Γ ⊢[PRAAx] lt z (size q r k f * size p r k f) ⋏
      (inst2 locate z (data q p r k f) ≐ pairRank q p (dimension r k) f i j) :=
  Simultaneous.Samples.covers hi hj hx hy

theorem entry_fixed (h : Γ ⊢[PRAAx] neg (inst2 keep g (params q r k f) ≐ zero))
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) (e : Γ ⊢[PRAAx] locked r k i j ≐ one) :
    let d := dimension r k
    Γ ⊢[PRAAx] digit q (Tuple.get q d (Tuple.code q d f g) l) (d*i+j) ≐
      digit q (Tuple.get q d (Tuple.origin q d f) l) (d*i+j) := by
  have a := Tuple.Fixed.fixed_at h hl hi hj
  unfold Tuple.Fixed.field at a
  ipra_rw [mask_at,e,one_mul,one_mul] at a
  exact a

#print axioms embedding
#print axioms retained
#print axioms covers
#print axioms entry_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
