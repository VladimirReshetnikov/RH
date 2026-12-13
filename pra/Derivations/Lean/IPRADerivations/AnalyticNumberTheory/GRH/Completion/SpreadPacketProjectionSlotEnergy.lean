import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSlotBlock

/-! Add the identities of the individual classes to obtain the exact energy discarded by row selection. The omitted part sums only the final K − D diagonal terms in each block. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum sum_canonical)
open GaussianRationalBlockSums (blockBody blockTotal sum_blocks)
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr)
open SpreadGramError (relation total)
open SpreadMatrixCompression (rowGram subst_rowGram energy)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (diagonal cyclic)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tailEnergy (Z D K C d : PTm n) :=
  sum tailBody C (tailData D K (rowGram Z (K*C) d))
ipra_subst tailEnergy

private theorem as_relation (x y z : PTm n) (e : Γ ⊢[PRAAx] qadd x y ≐ z) :
    Γ ⊢[PRAAx] relation qone qone x y z := by
  unfold relation
  ipra_rw [e.eqSymm] using [GaussianRationalHorner.subst_qmul]
  ipra_gauss_eq

private theorem unit (f : PTm 2) (C x : PTm n) :
    Γ ⊢[PRAAx] qmul qone (sum f C x) ≐ sum f C x := by
  have h : Γ ⊢[PRAAx] canonical (sum f C x) := sum_canonical _ _ _
  ipra_gauss_eq with [h]

theorem by_classes (Z K C d : PTm n) :
    Γ ⊢[PRAAx] energy Z (K*C) d ≐ blockTotal diagonal K C (rowGram Z (K*C) d) :=
  (cyclic (adjoint Z (K*C) d) Z d (K*C)).eqTrans (sum_blocks _ _ _ _)

theorem split_energy (Z D K C d : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (v : Γ ⊢[PRAAx] canonicalCells Z (K*C) d) :
    Γ ⊢[PRAAx] qadd (energy (kept Z D K C d) (D*C) d) (tailEnergy Z D K C d) ≐ energy Z (K*C) d := by
  refine (qadd_congr (by_classes _ _ _ _) (unit _ _ _).eqSymm).eqTrans
    (Prf.eqTrans ?_ ((unit _ _ _).eqTrans (by_classes _ _ _ _).eqSymm))
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hc] with [hd,h,v] using [subst_rowGram,subst_kept,subst_tailData,subst_canonicalCells,subst_qone]
  exact as_relation _ _ _ (slot_split _ _ _ _ _ _ hd h v hc)

#print axioms by_classes
#print axioms split_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
