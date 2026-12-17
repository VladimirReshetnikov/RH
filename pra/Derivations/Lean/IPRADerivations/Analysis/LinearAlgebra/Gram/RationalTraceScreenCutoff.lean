import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenGroupSigns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCutoffAgreement

/-! # Check the orbit cutoff bound on the original amplitudes

Only the sum at each output enters the defect. The partition used
for cancellation need not coincide with the action labels used to
estimate mixed and diagonal terms. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalCoupled (traceSimilarity subst_traceSimilarity)
open RationalMatrixAlgebra (matEq_of_eq subst_matEq)
open RationalMatrixFamilies
open RationalProjectedEnergy.OrbitTests (cutoffBound cutoff_of_agreement)
open TraceDiagram (orderAt subst_orderAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A R tag U L : PTm 2}
variable {M B m g t f y level N E a C P D q b r K z G H Y d v Z x k I : PTm n}

def partitions (X F A tag : PTm 2) (M B m g t f y N E a C K z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let v := pairT (var 0) (Syn.shift z)
    covers tag (Syn.shift B) (Syn.shift K) v ⋏
    groupSigns X F A tag (var 0) (Syn.shift B) (Syn.shift m) (Syn.shift g) (Syn.shift t)
      (Syn.shift f) (Syn.shift y) (Syn.shift N) (Syn.shift E) (Syn.shift a) (Syn.shift C) v)

theorem totals_of_partitions (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y level N E a C)
    (cert : Γ ⊢[PRAAx] partitions X F A tag M B m g t f y N E a C K z) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] agrees (pieceSum pieces) (pieceSum F) M
      (sumData m (succ B) (groupData B m (pairT B u) u)) (sumData m B u) m := by
  intro u pieces
  have checks := cert.allOpen
  unfold agrees u pieces
  ipra_enter [hi] with [ord,sim,hn,data] using [subst_orderAt,subst_traceSimilarity,
    subst_terms,subst_matEq,subst_inst2,subst_sumData,subst_groupData,subst_source]
  have row := checks.wk.impE hi
  have e := raw_total_of_group_signs c ord sim hn data hi row.andE₁ row.andE₂
  exact matEq_of_eq (e.eqTrans (pieceSum_at _ _ _ _ _).eqSymm)

theorem cutoff_of_partitions (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y level N E a C)
    (cert : Γ ⊢[PRAAx] partitions X F A tag M B m g t f y N E a C K z)
    (bound : Γ ⊢[PRAAx] cutoffBound U F L G H Y M d m B v (source N m g t f E C y) Z x k I) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] cutoffBound U pieces L G H Y M d m (succ B) v
      (groupData B m (pairT B u) u) Z x k I :=
  cutoff_of_agreement (totals_of_partitions c ord sim hn data cert) bound

#print axioms totals_of_partitions
#print axioms cutoff_of_partitions

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
