import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenDiscarded
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenTotal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupVanish

/-! # Cancel a partition of the discarded terms by their own motions

At a nonzero discarded term use its flag motion to test the sum of
its entire group. The partition can be chosen independently of the
action labels. If it uses those labels, each output piece is preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCoupled (traceSimilarity subst_traceSimilarity)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies
open TraceDiagram (orderAt subst_orderAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A R tag : PTm 2} {M B m g t f y L N E a C i P D q b r K z : PTm n}

def groupSigns (X F A tag : PTm 2) (i B m g t f y N E a C z : PTm n) :=
  let u := source N m g t f E C y
  let w := pairT i u
  let Z := discarded X F
  let v := groups B m z w
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    neg (matEq (inst2 Z (var 0) (Syn.shift w)) (zeroMat (Syn.shift m) (Syn.shift m))
      (Syn.shift m) (Syn.shift m)) ⟶
    selected (inst2 X (var 0) (Syn.shift w)) (inst2 A (Syn.shift i) (Syn.shift u))
      (Syn.shift g) (Syn.shift t) (Syn.shift f) (Syn.shift N) (Syn.shift E) (Syn.shift a)
      (Syn.shift C) (inst2 (grouped tag Z) (inst2 tag (var 0) (Syn.shift z)) (Syn.shift v))
      (Syn.shift m))

theorem zero_on_discarded (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (actions : Γ ⊢[PRAAx] groupSigns X F A tag i B m g t f y N E a C z) :
    Γ ⊢[PRAAx] zeroOnSupport tag (discarded X F) B m z (pairT i (source N m g t f E C y)) := by
  have laws := actions.allOpen
  unfold zeroOnSupport
  ipra_enter [hj,nz] with [ord,sim,hn,data,hi] using [subst_orderAt,subst_traceSimilarity,
    subst_terms,neg,subst_matEq,subst_zeroMat,subst_inst2,subst_groups,subst_source]
  simp only [Syn.shift,subst_pairT,subst_source,subst_groups] at laws
  have law := (laws.wk.wk.impE hj).impE nz
  have term := discarded_item data hi hj nz
  exact zero_of_failed_sign ord sim hn term.andE₂ term.andE₁ law

theorem raw_total_of_group_signs (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (cover : Γ ⊢[PRAAx] covers tag B K z)
    (actions : Γ ⊢[PRAAx] groupSigns X F A tag i B m g t f y N E a C z) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] inst2 (pieceSum pieces) i (sumData m (succ B) (groupData B m (pairT B u) u)) ≐
      matSum F B (pairT i u) m :=
  raw_total c A hi (groups_cancel (zero_on_discarded ord sim hn data hi actions) cover)

theorem piece_of_group_signs (j : PTm n) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (actions : Γ ⊢[PRAAx] groupSigns X F A tag i B m g t f y N E a C (pairT i z)) :
    let w := pairT i (groupData B m z (source N m g t f E C y))
    Γ ⊢[PRAAx] inst2 (byOutput tag F) j w ≐ inst2 (byOutput tag (screened X F)) j w :=
  output_eq (matEq_trans (matEq_of_eq (byOutput_at _ _ _ _ _ _ _ _))
    (group_vanishes j (zero_on_discarded ord sim hn data hi actions)))

#print axioms zero_on_discarded
#print axioms raw_total_of_group_signs
#print axioms piece_of_group_signs

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
