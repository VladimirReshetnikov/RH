import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRestrictedTuples
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRowBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRankSearch

/-! # A basis test for faithfulness of the packed restrictions

Each row of the testing basis is a projection row or a dual row
at one of the selected places. Equality of packed restrictions
therefore gives equality on the entire ambient module. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.MasterCertificate renaming entry → item
open LeanProofs.IPRA.Foundations.FilteredEnumeration (separates separatesFrom)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding entry
open RationalIntegralBlocks (integerRect integer_mul subst_integerRect)
open RationalMatrixAlgebra (matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G J Z B P W U L R X Y p a d f t h i j l : PTm n}

def sourceRow (G B P U p a d i j : PTm n) :=
  let row := rectKey (readRow U a a i) one a p
  (row ≐ rectKey (readRow P d a j) one a p) ⋎
    (row ≐ rectKey (readRow (pairedRows G B a d) d a j) one a p)

def coversRows (G B P U L R p a d f : PTm n) :=
  let l := item (Syn.shift L) (var 0)
  let j := item (Syn.shift R) (var 0)
  integerRect U a a ⋏ unitAt U p a ⋏
    Fm.all (lt (var 0) (Syn.shift a) ⟶ lt l (Syn.shift f) ⋏ lt j (Syn.shift d) ⋏
      sourceRow (Syn.shift G) (item (Syn.shift B) l) (item (Syn.shift P) l) (Syn.shift U)
        (Syn.shift p) (Syn.shift a) (Syn.shift d) (var 0) j)

ipra_subst sourceRow [subst_rectKey,subst_readRow,subst_pairedRows]
ipra_subst coversRows [Syn.shift_subst,Syn.subst_shift,subst_integerRect,subst_unitAt,subst_sourceRow,subst_entry]

theorem coversRows_at (c : Γ ⊢[PRAAx] coversRows G B P U L R p a d f) (hi : Γ ⊢[PRAAx] lt i a) :
    let l := item L i
    let j := item R i
    Γ ⊢[PRAAx] lt l f ⋏ lt j d ⋏ sourceRow G (item B l) (item P l) U p a d i j := by
  intro l j
  ipra_elim c.andE₂.andE₂ at i with [hi] using [subst_sourceRow,subst_entry]

private theorem compareRow (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integerRect U a a)
    (v : Γ ⊢[PRAAx] integerRect P d a) (x : Γ ⊢[PRAAx] integerRect X a a)
    (y : Γ ⊢[PRAAx] integerRect Y a a) (hi : Γ ⊢[PRAAx] lt i a) (hj : Γ ⊢[PRAAx] lt j d)
    (e : Γ ⊢[PRAAx] rectKey (readRow U a a i) one a p ≐ rectKey (readRow P d a j) one a p)
    (same : Γ ⊢[PRAAx] rectKey (matMul P X d a a) d a p ≐ rectKey (matMul P Y d a a) d a p) :
    Γ ⊢[PRAAx] rectKey (matMul (readRow U a a i) X one a a) one a p ≐
      rectKey (matMul (readRow U a a i) Y one a a) one a p := by
  have ui := integer_readRow u hi
  have vj := integer_readRow v hj
  exact (rectKey_mul_right hp ui vj x e).eqTrans ((readRow_product hp v x y hj same).eqTrans
    (rectKey_mul_right hp ui vj y e).eqSymm)

theorem sourceRow_equal (hp : Γ ⊢[PRAAx] le one p) (g : Γ ⊢[PRAAx] integerRect G a a)
    (u : Γ ⊢[PRAAx] integerRect U a a) (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (y : Γ ⊢[PRAAx] integerRect Y a a)
    (hi : Γ ⊢[PRAAx] lt i a) (hj : Γ ⊢[PRAAx] lt j d)
    (e : Γ ⊢[PRAAx] sourceRow G B P U p a d i j)
    (same : Γ ⊢[PRAAx] (rectKey (matMul P X d a a) d a p ≐ rectKey (matMul P Y d a a) d a p) ⋏
      (rectKey (matMul (pairedRows G B a d) X d a a) d a p ≐
        rectKey (matMul (pairedRows G B a d) Y d a a) d a p)) :
    Γ ⊢[PRAAx] rectKey (matMul (readRow U a a i) X one a a) one a p ≐
      rectKey (matMul (readRow U a a i) Y one a a) one a p := by
  unfold sourceRow at e
  ipra_cases e as [left,right] with [hp,g,u,r,x,y,hi,hj,same]
  · exact compareRow hp u r.andE₂.andE₁ x y hi hj left same.andE₁
  exact compareRow hp u (pairedRows_integer g r.andE₁) x y hi hj right same.andE₂

theorem restrictedTuple_injective (hp : Γ ⊢[PRAAx] le one p)
    (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h)
    (s : Γ ⊢[PRAAx] summands J B P W p a d h f)
    (c : Γ ⊢[PRAAx] coversRows G B P U L R p a d f)
    (x : Γ ⊢[PRAAx] integerRect X a a) (y : Γ ⊢[PRAAx] integerRect Y a a)
    (m : Γ ⊢[PRAAx] stabilizes G J Z X p a t h) (v : Γ ⊢[PRAAx] stabilizes G J Z Y p a t h)
    (eq : Γ ⊢[PRAAx] restrictedTuple B P X p a d f ≐ restrictedTuple B P Y p a d f) :
    Γ ⊢[PRAAx] rectKey X a a p ≐ rectKey Y a a p := by
  apply rectKey_of_rows hp c.andE₁ c.andE₂.andE₁ x y
  unfold rowTests
  ipra_enter [hi] with [hp,frame,s,c,x,y,m,v,eq] using [subst_integralFrame,subst_summands,
    subst_coversRows,subst_integerRect,subst_stabilizes,subst_restrictedTuple,
    subst_rectKey,subst_readRow,RationalMatrixAlgebra.subst_matMul]
  have row := coversRows_at c hi
  have hl := row.andE₁
  have slot := summands_at s hl
  have j := frame.andE₂.andE₁
  have cx := commutes_summand hp j x slot m.andE₂.andE₂.andE₂
  have cy := commutes_summand hp j y slot v.andE₂.andE₂.andE₂
  refine sourceRow_equal hp frame.andE₁ c.andE₁ slot.andE₁ x y hi row.andE₂.andE₁ row.andE₂.andE₂
    (restriction_rows_equal hp frame.andE₁ slot.andE₁ x y m.andE₁ m.andE₂.andE₂.andE₁ v.andE₂.andE₂.andE₁ cx cy ?_)
  exact (restrictedTuple_get _ _ _ _ _ hp hl).eqSymm.eqTrans
    ((Tuple.get_congr _ _ _ eq).eqTrans (restrictedTuple_get _ _ _ _ _ hp hl))

theorem restrictionMap_separates (hp : Γ ⊢[PRAAx] le one p)
    (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h)
    (s : Γ ⊢[PRAAx] summands J B P W p a d h f)
    (c : Γ ⊢[PRAAx] coversRows G B P U L R p a d f) :
    let u := coordinates B P p a d f
    Γ ⊢[PRAAx] separates memberProgram restrictionMap restrictionMap (pw (pw p a) a)
      (frameContext G J Z p a t h) u u := by
  dsimp only [separates,separatesFrom]
  ipra_enter [hi,m,hj,v,e,_copy] with [hp,frame,s,c] using [subst_integralFrame,subst_summands,
    subst_coversRows,subst_coordinates,subst_frameContext,subst_inst2]
  ipra_rw [restrictionMap_at,restrictionMap_at] at e
  exact (readRect_key hp hi).eqSymm.eqTrans
    ((restrictedTuple_injective hp frame s c (readRect_integer _ _ _ _) (readRect_integer _ _ _ _)
      (stabilizes_of_member m) (stabilizes_of_member v) e).eqTrans (readRect_key hp hj))

#print axioms restrictedTuple_injective
#print axioms restrictionMap_separates

end LeanProofs.IPRA.Analysis.RationalLatticeBox
