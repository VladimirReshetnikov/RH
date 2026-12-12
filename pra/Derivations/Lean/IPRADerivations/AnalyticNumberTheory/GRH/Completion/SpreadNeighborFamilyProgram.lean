import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyLayout

/-! Install the trace family before choosing representatives.
The source table used in the adjugate calculation reads the
same compact representative as the stored ambient form, but
without its prime square. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborTraceScale (scaled subst_scaled)
open GaussianRationalHorner (qmul)
open GaussianRationalFiniteProduct (qprod)
open GaussianScalarDeterminant (scalarDet)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborRepeatedTrace (presented determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withFamily (A : Program) (F : Family) : Program :=
  {A with base := {A.base with forms := F.forms, size := F.size}}

def ordinaryTable (A : Program) (F : Family) : PTm 2 :=
  inst2 F.ordinary zero (pairT (A.reprAt (var 0) (var 1)) (var 1))

theorem ordinary_at (A : Program) (F : Family) (t y : PTm n) :
    inst2 (A.ordinaryTable F) t y = inst2 F.ordinary zero (pairT (A.reprAt t y) y) := by
  ipra_eval [ordinaryTable,subst_reprAt]

theorem family_current (A : Program) (F : Family) (t i x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 F.split (pairT i x))) :
    let B := A.withFamily F
    let y := pairT (succ i) x
    let p := inst1 F.split (pairT i x)
    Γ ⊢[PRAAx] scaled (inst2 B.forms zero (pairT zero (pairT t y)))
      (inst2 (B.ordinaryTable F) t y) (signed (p*p) zero) (inst1 B.base.size y) := by
  intro B y p
  rw [ordinary_at]
  ipra_rw [ambient_at] using [subst_scaled]
  exact F.current zero (B.reprAt t y) i x hp

theorem family_old (A : Program) (F : Family) (t i x b : PTm n) :
    let B := A.withFamily F
    let z := pairT i x
    let M := inst1 B.base.size z
    let C := inst2 F.reference zero x
    let D := inst1 F.discriminant x
    (Γ ⊢[PRAAx] le one (F.width x)) →
    (Γ ⊢[PRAAx] scalarDet C (F.width x) ≐ signed D zero) →
    (Γ ⊢[PRAAx] presented (inst2 (B.ordinaryTable F) t z) C b (F.width x) i M) →
    (Γ ⊢[PRAAx] qmul (qprod (var 1) M (inst1 F.adjust z))
      (scalarDet (inst2 B.forms zero (pairT zero (pairT t z))) M) ≐ signed (pw D i) zero) := by
  intro B z M C D hm hc e
  refine Prf.eqTrans ?_ (determinant hm hc e)
  rw [ordinary_at,F.adjust_at]
  ipra_rw [ambient_at] using [GaussianScalarDeterminant.subst_scalarDet,GaussianRationalHorner.subst_qmul]
  exact SpreadNeighborReciprocalScale.cancel (F.scaled_at zero (B.reprAt t z) z)
    (F.price_positive z) (.eqRefl _)

#print axioms family_old
#print axioms family_current

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
