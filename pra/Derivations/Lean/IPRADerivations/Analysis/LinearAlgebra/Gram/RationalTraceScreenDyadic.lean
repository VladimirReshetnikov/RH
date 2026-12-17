import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseDyadicTable
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenCutoffSource

/-! # The orbit cutoff test with a dyadic sample table

At each output sum all the discarded weights before applying the
phase shift. A simultaneous change of sample and discarded row
leaves the screened and raw totals equal. This supplies the direct
cutoff test without any additional condition on the motion matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (matEq_of_eq subst_matEq)
open RationalMatrixFamilies
open RationalNegacyclic.Dyadic (Table)
open RationalProjectedEnergy.OrbitTests (cutoffBound cutoff_of_agreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S : Table} {X p q T U L : PTm 2}
variable {M B m g t f y N E a C G H Y d v Z x k I i w : PTm n}

theorem dyadic_total (c : Cut 2) (A : PTm 2) (hi : Γ ⊢[PRAAx] lt i M)
    (test : Γ ⊢[PRAAx] S.test (check X) blocks p q T B m (pairT i (input w m g t f y))) :
    let u := input w m g t f y
    let pieces := byOutput (labels c X A) (screened X (S.raw width))
    Γ ⊢[PRAAx] inst2 (pieceSum pieces) i (sumData m (succ B) (groupData B m (pairT B u) u)) ≐
      matSum (S.raw width) B (pairT i u) m := by
  refine raw_total c A hi (Table.cancel (width_at _ _ _ _ _ _ _ _) ?_ test)
  unfold widths
  ipra_enter [_hk] using [subst_inst2,subst_pairT,subst_input]
  exact width_at _ _ _ _ _ _ _ _

def dyadicTests (S : Table) (X p q T : PTm 2) (M B m u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    S.test (check X) blocks p q T (Syn.shift B) (Syn.shift m) (pairT (var 0) (Syn.shift u)))

ipra_subst dyadicTests [Syn.shift_subst,Syn.subst_shift,Table.subst_test]

theorem dyadic_totals (c : Cut 2) (A : PTm 2)
    (test : Γ ⊢[PRAAx] dyadicTests S X p q T M B m (source N m g t f E C y)) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X (S.raw width))
    Γ ⊢[PRAAx] agrees (pieceSum pieces) (pieceSum (S.raw width)) M
      (sumData m (succ B) (groupData B m (pairT B u) u)) (sumData m B u) m := by
  intro u pieces
  have rows := test.allOpen
  unfold agrees u pieces
  ipra_enter [hi] using [subst_matEq,subst_inst2,subst_sumData,subst_groupData,subst_source]
  have row := rows.wk.impE hi
  simp only [Syn.shift,subst_source] at row
  have e := dyadic_total c A hi row
  exact matEq_of_eq (e.eqTrans (pieceSum_at _ _ _ _ _).eqSymm)

theorem dyadic_cutoff (c : Cut 2) (A : PTm 2) (a : PTm n)
    (test : Γ ⊢[PRAAx] dyadicTests S X p q T M B m (source N m g t f E C y))
    (bound : Γ ⊢[PRAAx] cutoffBound U (S.raw width) L G H Y M d m B v
      (source N m g t f E C y) Z x k I) :
    Γ ⊢[PRAAx] CutoffSource.direct.checks c X (S.raw width) A U L
      M B m g t f y N E a C G H Y d v Z x k I :=
  cutoff_of_agreement (dyadic_totals c A test) bound

#print axioms dyadic_total
#print axioms dyadic_totals
#print axioms dyadic_cutoff

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
