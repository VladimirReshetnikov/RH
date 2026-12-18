import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSublevel
import IPRADerivations.Foundations.FilteredProductBound

/-! # Count a modular stabilizer from two local descriptions

At each modulus, encode a bounded stabilizer matrix as one retained
rank, with a decoder recovering the matrix key. The two local ranks
then separate all keys at the product level by the Chinese remainder
theorem. No surjectivity at either place is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sends separates separatesFrom rank rank_le_product)
open RationalIntegralBlocks (subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M p q a t h i j k G J Z N P x y u v : PTm n}
  {K L A B D E : PTm 2}

def localRanks (K A D : PTm 2) (G J Z p a t h N x u : PTm n) :=
  Fm.all (lt (var 0) (pw (pw (Syn.shift p) (Syn.shift a)) (Syn.shift a)) ⟶
    stabilizes (Syn.shift G) (Syn.shift J) (Syn.shift Z)
      (readRect (Syn.shift p) (Syn.shift a) (Syn.shift a) (var 0))
      (Syn.shift p) (Syn.shift a) (Syn.shift t) (Syn.shift h) ⟶
    let r := inst2 A (var 0) (Syn.shift u)
    lt r (Syn.shift N) ⋏ neg (inst2 K r (Syn.shift x) ≐ zero) ⋏
      inst2 D r (Syn.shift u) ≐ var 0)

ipra_subst localRanks [Syn.shift_subst,Syn.subst_shift,subst_stabilizes,subst_readRect]

theorem localRanks_at (ok : Γ ⊢[PRAAx] localRanks K A D G J Z p a t h N x u)
    (hi : Γ ⊢[PRAAx] lt i (pw (pw p a) a))
    (stab : Γ ⊢[PRAAx] stabilizes G J Z (readRect p a a i) p a t h) :
    let r := inst2 A i u
    Γ ⊢[PRAAx] lt r N ⋏ neg (inst2 K r x ≐ zero) ⋏ inst2 D r u ≐ i := by
  intro r
  ipra_elim ok at i with [hi,stab] using [localRanks,subst_stabilizes,subst_readRect,subst_inst2]

private def input (M a p u : PTm n) := pairT (pairT M a) (pairT p u)
ipra_subst input

private def reduced (A : PTm 2) : PTm 2 :=
  let m := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  inst2 A (reduceKey m d d (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

private theorem reduced_at (A : PTm 2) (M a p u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (reduced A) i (input M a p u) ≐ inst2 A (reduceKey M a a p i) u := by
  ipra_eval [reduced,input,subst_reduceKey]
  refine congrInst2 A ?_ ?_
  · unfold input
    ipra_rw* [fst_pair,snd_pair] using [subst_reduceKey]
  unfold input
  ipra_pair_simp

private theorem image_of_member (hm : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le one p)
    (level : Γ ⊢[PRAAx] M ≐ p*k) (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h)
    (ok : Γ ⊢[PRAAx] localRanks K A D G J Z p a t h N x u)
    (kept : Γ ⊢[PRAAx] neg (inst2 memberProgram i (frameContext G J Z M a t h) ≐ zero)) :
    let r := inst2 (reduced A) i (input M a p u)
    Γ ⊢[PRAAx] lt r N ⋏ neg (inst2 K r x ≐ zero) ⋏ inst2 D r u ≐ reduceKey M a a p i := by
  dsimp only
  ipra_rw* [reduced_at] using [subst_inst2]
  exact localRanks_at ok (rectKey_lt _ _ _ hp) (stabilizes_reduction hm hp level frame kept)

private theorem maps_reduction (hm : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le one p)
    (level : Γ ⊢[PRAAx] M ≐ p*k) (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h)
    (ok : Γ ⊢[PRAAx] localRanks K A D G J Z p a t h N x u) :
    Γ ⊢[PRAAx] sends memberProgram K (reduced A) (pw (pw M a) a) N (frameContext G J Z M a t h)
      x (input M a p u) := by
  unfold sends
  ipra_enter [_hi,kept] with [hm,hp,level,frame,ok] using
    [subst_input,subst_integralFrame,subst_frameContext,subst_localRanks]
  have r := image_of_member hm hp level frame ok kept
  exact .andI r.andE₁ r.andE₂.andE₁

theorem stabilizerCount_le_product (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (cop : Γ ⊢[PRAAx] coprimeLevel q p) (level : Γ ⊢[PRAAx] M ≐ q*p)
    (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h)
    (l : Γ ⊢[PRAAx] localRanks K A D G J Z q a t h N x u)
    (r : Γ ⊢[PRAAx] localRanks L B E G J Z p a t h P y v) :
    Γ ⊢[PRAAx] le (stabilizerCount G J Z M a t h) (rank K N x * rank L P y) := by
  have hm := le_congr (.eqRefl _) level.eqSymm (Common.one_le_mul _ _ hq hp)
  have flip := level.eqTrans (mul_comm _ _)
  refine rank_le_product (maps_reduction hm hq level frame l) (maps_reduction hm hp flip frame r) ?_
  unfold separates separatesFrom
  ipra_enter [hi,si,hj,sj,left,right] with [hm,hq,hp,cop,level,flip,frame,l,r] using
    [subst_input,subst_integralFrame,subst_frameContext,subst_localRanks,subst_coprimeLevel]
  refine reduceKey_injective hq hp cop level hi hj ?_ ?_
  · exact (image_of_member hm hq level frame l si).andE₂.andE₂.eqSymm.eqTrans
      ((congrInst2 D left (.eqRefl _)).eqTrans (image_of_member hm hq level frame l sj).andE₂.andE₂)
  exact (image_of_member hm hp flip frame r si).andE₂.andE₂.eqSymm.eqTrans
    ((congrInst2 E right (.eqRefl _)).eqTrans (image_of_member hm hp flip frame r sj).andE₂.andE₂)

#print axioms stabilizerCount_le_product

end LeanProofs.IPRA.Analysis.RationalLatticeBox
