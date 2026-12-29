import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMoveAddition
import IPRADerivations.Foundations.SingleIndexSums

/-! # The unique translation between two indexed shear moves

Use one seed for the whole list. At vertex i, move a arrives at i + a.
The move to vertex j is j + (−i). Thus each ordered pair has multiplicity
one, including when several moves have the same label. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.SingleIndexSums (single_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q P m t W T h i j a b x : PTm n}

def shearMoveIndex (q P m t W T h i j : PTm n) :=
  shearSumIndex q P m t W T h j (shearNegIndex q P m t W T h i)

ipra_subst shearMoveIndex [subst_shearSumIndex,subst_shearNegIndex]

theorem shearSumIndex_eq (q P m t W T h : PTm n) (l : Γ ⊢[PRAAx] i ≐ j) (r : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] shearSumIndex q P m t W T h i a ≐ shearSumIndex q P m t W T h j b := by
  ipra_rw [l,r] using [subst_shearSumIndex]

theorem shearSumIndex_comm (m t W T h i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] shearSumIndex q P m t W T h i j ≐ shearSumIndex q P m t W T h j i :=
  shearEncode_eq q P m t W T h (add_comm _ _ _ _ hq) (add_comm _ _ _ _ hp)

theorem shearMoveIndex_spec (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (hi : Γ ⊢[PRAAx] lt i (shearDegree q P m t W T))
    (hj : Γ ⊢[PRAAx] lt j (shearDegree q P m t W T)) :
    let a := shearMoveIndex q P m t W T h i j
    Γ ⊢[PRAAx] lt a (shearDegree q P m t W T) ⋏ shearSumIndex q P m t W T h i a ≐ j := by
  have v := shearNegIndex_spec hp hq e hc hi
  refine .andI (shearSumIndex_spec hp hq e hc hj v.andE₁).andE₁ ?_
  exact ipra_chain [shearSumIndex_comm m t W T h _ _ (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hq), shearSumIndex_eq q P m t W T h (.eqRefl _) v.andE₂.andE₂.andE₂.eqSymm,
    shearSumIndex_return hp hq e hc hj v.andE₁]

theorem shearMoveIndex_unique (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (hi : Γ ⊢[PRAAx] lt i (shearDegree q P m t W T))
    (ha : Γ ⊢[PRAAx] lt a (shearDegree q P m t W T))
    (hit : Γ ⊢[PRAAx] shearSumIndex q P m t W T h i a ≐ j) :
    Γ ⊢[PRAAx] shearMoveIndex q P m t W T h i j ≐ a := by
  have r := hit.eqSymm.eqTrans (shearSumIndex_comm m t W T h i a
    (le_trans Common.one_le_two hp) (le_trans Common.one_le_two hq))
  exact (shearSumIndex_eq q P m t W T h r (.eqRefl _)).eqTrans (shearSumIndex_return hp hq e hc ha hi)

theorem shearMoveIndex_reverse (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (hi : Γ ⊢[PRAAx] lt i (shearDegree q P m t W T))
    (hj : Γ ⊢[PRAAx] lt j (shearDegree q P m t W T)) :
    let a := shearMoveIndex q P m t W T h i j
    let b := shearNegIndex q P m t W T h a
    Γ ⊢[PRAAx] lt b (shearDegree q P m t W T) ⋏ shearSumIndex q P m t W T h j b ≐ i ⋏
      shearMoveIndex q P m t W T h j i ≐ b := by
  have u := shearMoveIndex_spec hp hq e hc hi hj
  have v := (shearNegIndex_spec hp hq e hc u.andE₁).andE₁
  have back := (shearSumIndex_eq q P m t W T h u.andE₂.eqSymm (.eqRefl _)).eqTrans
    (shearSumIndex_return hp hq e hc hi u.andE₁)
  exact ipra_and [v,back,shearMoveIndex_unique hp hq e hc hj v back]

theorem shearSumIndex_eqb (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (hi : Γ ⊢[PRAAx] lt i (shearDegree q P m t W T))
    (hj : Γ ⊢[PRAAx] lt j (shearDegree q P m t W T))
    (ha : Γ ⊢[PRAAx] lt a (shearDegree q P m t W T)) :
    Γ ⊢[PRAAx] eqb (shearSumIndex q P m t W T h i a) j ≐ eqb (shearMoveIndex q P m t W T h i j) a := by
  have hit := (shearMoveIndex_spec hp hq e hc hi hj).andE₂
  refine Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE ?_))) (.impI ?_)
  · exact (shearSumIndex_eq q P m t W T h (.eqRefl i) Prf.hyp0.eqSymm).eqTrans hit.wk.wk
  exact shearMoveIndex_unique hp.wk hq.wk e.wk hc.wk hi.wk ha.wk .hyp0

/-- Every entry of the incidence matrix is one. The summand reader may
use any encoding of the endpoints and seed. -/
theorem shearSumIndex_count (f : PTm 2)
    (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (hi : Γ ⊢[PRAAx] lt i (shearDegree q P m t W T))
    (hj : Γ ⊢[PRAAx] lt j (shearDegree q P m t W T))
    (read : Γ ⊢[PRAAx] Fm.all (lt (var 0) (shearDegree (Syn.shift q) (Syn.shift P)
        (Syn.shift m) (Syn.shift t) (Syn.shift W) (Syn.shift T)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ eqb (shearSumIndex (Syn.shift q) (Syn.shift P)
        (Syn.shift m) (Syn.shift t) (Syn.shift W) (Syn.shift T) (Syn.shift h) (Syn.shift i) (var 0))
          (Syn.shift j))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (shearDegree q P m t W T) x ≐ one := by
  refine single_sum f _ _ one x (shearMoveIndex_spec hp hq e hc hi hj).andE₁ ?_
  ipra_enter [ha] with [hp,hq,e,hc,hi,hj] using
    [subst_shearDegree,subst_constantShearCounts,subst_shearMoveIndex]
  exact (read.allOpen.wk.impE ha).eqTrans
    ((shearSumIndex_eqb hp hq e hc hi hj ha).eqTrans (Common.mul_one_right _).eqSymm)

#print axioms shearSumIndex_eq
#print axioms shearSumIndex_comm
#print axioms shearMoveIndex_spec
#print axioms shearMoveIndex_unique
#print axioms shearMoveIndex_reverse
#print axioms shearSumIndex_eqb
#print axioms shearSumIndex_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
