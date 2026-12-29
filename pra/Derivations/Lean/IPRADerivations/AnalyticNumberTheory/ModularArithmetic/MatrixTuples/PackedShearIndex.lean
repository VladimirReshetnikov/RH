import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAffineChoice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMatrixSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearReversal
import IPRADerivations.Core.Conjunction

/-! # Indexing the shear moves by a label and a rank

Each label uses the same range of ranks. Reversal negates the label
and the selected solution, then computes the new rank in the fiber
over the opposite label. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec rank_lt_size sel_rank)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q P m t W T h R S Z X j : PTm n}

def shearSelect (q P m t W T h R j : PTm n) :=
  sel affineHomTest j (size P m t) (affineHomData P m t W T (shearTarget q P m t W h R))

def shearIndex (q P m t W T h R Z : PTm n) :=
  rank affineHomTest Z (affineHomData P m t W T (shearTarget q P m t W h R))

def shearReverseIndex (q P m t W T h R j : PTm n) :=
  let Z := shearSelect q P m t W T h R j
  shearIndex q P m t W T h (sub q m t zero R) (sub P m t zero Z)

ipra_subst shearSelect [subst_sel,subst_size,subst_affineHomData,subst_shearTarget]
ipra_subst shearIndex [rank,subst_affineHomData,subst_shearTarget]
ipra_subst shearReverseIndex [subst_shearIndex,subst_sub,subst_shearSelect]

theorem shearRank_eq (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (hr : Γ ⊢[PRAAx] lt R (size q m t)) :
    Γ ⊢[PRAAx] rank affineHomTest (size P m t) (affineHomData P m t W T (shearTarget q P m t W h R))
      ≐ homCount P m t W T := by
  have eq : Γ ⊢[PRAAx] shearCount q P m t W T h R ≐ homCount P m t W T := by
    ipra_elim hc at R with [hr] using [constantShearCounts,subst_size,subst_shearCount,subst_homCount]
  exact (affineHomCount_rank _ _ _ _ _ _).eqSymm.eqTrans eq

theorem shearSelect_spec (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (hr : Γ ⊢[PRAAx] lt R (size q m t)) (hj : Γ ⊢[PRAAx] lt j (homCount P m t W T)) :
    let Z := shearSelect q P m t W T h R j
    Γ ⊢[PRAAx] shearMove q P m t W T h R Z ⋏ shearIndex q P m t W T h R Z ≐ j := by
  have u := sel_spec affineHomTest (lt_congr (.eqRefl _) (shearRank_eq hc hr).eqSymm hj)
  refine .andI (.andI hr (.andI u.andE₁ ?_)) u.andE₂.andE₂
  exact eq_of_eqb_ne (.impI (u.andE₂.andE₁.wk.impE ((affineHomTest_at _ _ _ _ _ _ _).eqTrans .hyp0)))

theorem shearIndex_spec (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (move : Γ ⊢[PRAAx] shearMove q P m t W T h R Z) :
    let j := shearIndex q P m t W T h R Z
    Γ ⊢[PRAAx] lt j (homCount P m t W T) ⋏ shearSelect q P m t W T h R j ≐ Z := by
  unfold shearMove at move
  ipra_obtain ⟨hr,hz,eq⟩ := move
  have hit := (affineHomTest_at _ _ _ _ _ _ _).eqTrans (eqb_of_eq eq)
  have kept : Γ ⊢[PRAAx] neg (inst2 affineHomTest Z (affineHomData P m t W T
      (shearTarget q P m t W h R)) ≐ zero) := .impI (one_ne_zero _ (hit.wk.eqSymm.eqTrans .hyp0))
  exact .andI (lt_congr (.eqRefl _) (shearRank_eq hc hr) (rank_lt_size _ hz kept)) (sel_rank _ hz kept)

theorem shearIndex_eq (q P m t W T h : PTm n) (a : Γ ⊢[PRAAx] R ≐ S) (b : Γ ⊢[PRAAx] Z ≐ X) :
    Γ ⊢[PRAAx] shearIndex q P m t W T h R Z ≐ shearIndex q P m t W T h S X := by
  ipra_rw [a,b] using [subst_shearIndex]

private theorem opposite_eq (P m t : PTm n) (a : Γ ⊢[PRAAx] Z ≐ X) :
    Γ ⊢[PRAAx] sub P m t zero Z ≐ sub P m t zero X := by
  ipra_rw [a] using [subst_sub]

theorem shearReverseIndex_spec (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (hr : Γ ⊢[PRAAx] lt R (size q m t)) (hj : Γ ⊢[PRAAx] lt j (homCount P m t W T)) :
    let S := sub q m t zero R
    let i := shearReverseIndex q P m t W T h R j
    let Z := shearSelect q P m t W T h R j
    Γ ⊢[PRAAx] lt S (size q m t) ⋏ lt i (homCount P m t W T) ⋏
      shearSelect q P m t W T h S i ≐ sub P m t zero Z ⋏
      sub q m t zero S ≐ R ⋏ shearReverseIndex q P m t W T h S i ≐ j := by
  have u := shearSelect_spec hc hr hj
  have rev := shearMove_reverse hp hq e u.andE₁
  have v := shearIndex_spec hc rev.andE₁
  have back := (opposite_eq P m t v.andE₂).eqTrans rev.andE₂.andE₂
  have rankBack := (shearIndex_eq q P m t W T h rev.andE₂.andE₁ back).eqTrans u.andE₂
  exact ipra_and [rev.andE₁.andE₁,v.andE₁,v.andE₂,rev.andE₂.andE₁,rankBack]

#print axioms shearRank_eq
#print axioms shearSelect_spec
#print axioms shearIndex_spec
#print axioms shearIndex_eq
#print axioms shearReverseIndex_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
