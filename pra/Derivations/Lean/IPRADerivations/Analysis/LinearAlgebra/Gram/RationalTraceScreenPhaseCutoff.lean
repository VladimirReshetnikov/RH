import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenPhaseTotal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCutoffAgreement

/-! # An orbit cutoff estimate by reweighting the phase samples

The argument only transfers the estimate on the raw sum. It needs
no agreement of the individual labels after reweighting. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen.PhaseFamily

open_ipra
open RationalCoupled (traceSimilarity subst_traceSimilarity)
open RationalMatrixAlgebra (matEq_of_eq subst_matEq)
open RationalMatrixFamilies
open RationalProjectedEnergy.OrbitTests (cutoffBound cutoff_of_agreement)
open TraceDiagram (orderAt subst_orderAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S : PhaseFamily} {X F A U L : PTm 2}
variable {M B m g t f y N E a C P D q b r K J w h G H Y d v Z x k I : PTm n}

def checks (S : PhaseFamily) (X F A : PTm 2) (M B K J w h m g t f y N E a C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    S.atOutput X F A (var 0) (Syn.shift B) (Syn.shift K) (Syn.shift J) (Syn.shift w) (Syn.shift h)
      (Syn.shift m) (Syn.shift g) (Syn.shift t) (Syn.shift f) (Syn.shift y)
      (Syn.shift N) (Syn.shift E) (Syn.shift a) (Syn.shift C))

theorem totals_of_phases (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (cert : Γ ⊢[PRAAx] S.checks X F A M B K J w h m g t f y N E a C) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] agrees (pieceSum pieces) (pieceSum F) M
      (sumData m (succ B) (groupData B m (pairT B u) u)) (sumData m B u) m := by
  intro u pieces
  have checks := cert.allOpen
  unfold agrees u pieces
  ipra_enter [hi] with [ord,sim,hn] using [subst_orderAt,subst_traceSimilarity,
    subst_matEq,subst_inst2,subst_sumData,subst_groupData,subst_source]
  have row := checks.wk.impE hi
  have e := total c ord sim hn hi row
  exact matEq_of_eq (e.eqTrans (pieceSum_at _ _ _ _ _).eqSymm)

theorem cutoff_of_phases (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (cert : Γ ⊢[PRAAx] S.checks X F A M B K J w h m g t f y N E a C)
    (bound : Γ ⊢[PRAAx] cutoffBound U F L G H Y M d m B v (source N m g t f E C y) Z x k I) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] cutoffBound U pieces L G H Y M d m (succ B) v
      (groupData B m (pairT B u) u) Z x k I :=
  cutoff_of_agreement (totals_of_phases c ord sim hn cert) bound

#print axioms totals_of_phases
#print axioms cutoff_of_phases

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen.PhaseFamily
