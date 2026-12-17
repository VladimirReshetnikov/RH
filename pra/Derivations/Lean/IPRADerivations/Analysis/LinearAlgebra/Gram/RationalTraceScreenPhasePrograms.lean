import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenPhaseCutoff
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightRepresentatives

/-! # Compute both weight tables from a single list and a sample key

The output payload supplies the four lengths. The raw matrix program
sums the original weights. For each sample the adapted program sends
the discarded weights to representatives with the same key and flag
test result. Only the actions on these new sums need to be checked. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalMatrixFamilies
open RationalMatrixAlgebra (matEq_of_eq subst_matEq)
open RationalNegacyclic (data subst_data)
open WeightRepresentatives (collected balanced)

structure PhasePrograms where
  rows : PTm 2
  length : PTm 2
  dimension : PTm 2
  halfPeriod : PTm 2
  key : PTm 2
  weight : PTm 2
  metric : PTm 2
  left : PTm 2
  right : PTm 2
  transport : PTm 2
  phase : PTm 2
  forward : PTm 2
  inverse : PTm 2

namespace PhasePrograms

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S : PhasePrograms} {X A : PTm 2} {M i B J b d m g t f y N E a C z : PTm n}

def count (S : PhasePrograms) := inst2 S.rows (zero : PTm 2) (var 1)

def family (S : PhasePrograms) (X : PTm 2) : PhaseFamily where
  original := S.weight
  adapted := collected (check X) blocks S.key S.count S.weight
  motion := X
  metric := S.metric
  left := S.left
  right := S.right
  transport := S.transport
  phase := S.phase
  forward := S.forward
  inverse := S.inverse

def raw (S : PhasePrograms) : PTm 2 :=
  let w := var 1
  let read := fun F : PTm 2 => inst2 F zero w
  let m := read width
  let x := data (read S.dimension) (read S.halfPeriod) m w
  let G := RationalNegacyclic.products S.metric S.left S.right
  inst2 (rowTotals (distributed S.weight G)) (var 0) (totalsData (read S.length) m (weightsData m w x))

def lengths (S : PhasePrograms) (B J b d z : PTm n) :=
  inst2 S.rows zero z ≐ B ⋏ inst2 S.length zero z ≐ J ⋏
  inst2 S.dimension zero z ≐ b ⋏ inst2 S.halfPeriod zero z ≐ d

ipra_subst lengths [subst_inst2]

theorem row_counts (sizes : Γ ⊢[PRAAx] S.lengths B J b d z) :
    Γ ⊢[PRAAx] widths S.count J z B := by
  have e := sizes.andE₁
  unfold widths
  ipra_enter [_hj] with [e] using [subst_inst2]
  change _ ⊢[PRAAx] Syn.subst ![var 0,Syn.shift z] S.count ≐ Syn.shift B
  simp only [count,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero,Syn.shift]
  exact e

theorem original_rows (X : PTm 2) (sizes : Γ ⊢[PRAAx] S.lengths B J b d z)
    (hm : Γ ⊢[PRAAx] inst2 width zero z ≐ m) :
    Γ ⊢[PRAAx] agrees S.raw (rowTotals (distributed S.weight (S.family X).samples)) B z
      (totalsData J m (weightsData m z (data b d m z))) m := by
  unfold agrees
  ipra_enter [_hk] with [sizes,hm] using [subst_lengths,subst_inst2,subst_matEq,
    subst_totalsData,subst_weightsData,subst_data]
  apply matEq_of_eq
  change _ ⊢[PRAAx] Syn.subst ![var 0,Syn.shift z] S.raw ≐ _
  simp only [raw,subst_inst2,subst_totalsData,subst_weightsData,subst_data,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero,Syn.shift]
  dsimp only [PhaseFamily.samples,family]
  ipra_rw [hm,sizes.andE₂.andE₁,sizes.andE₂.andE₂.andE₁,sizes.andE₂.andE₂.andE₂]
    using [subst_inst2,subst_totalsData,subst_weightsData,subst_data]

def tests (S : PhasePrograms) (X A : PTm 2) (M B J b d m g t f y N E a C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let u := source (Syn.shift N) (Syn.shift m) (Syn.shift g) (Syn.shift t) (Syn.shift f)
      (Syn.shift E) (Syn.shift C) (Syn.shift y)
    S.lengths (Syn.shift B) (Syn.shift J) (Syn.shift b) (Syn.shift d) (pairT (var 0) u) ⋏
    (S.family X).actions (inst2 A (var 0) u) (var 0) (Syn.shift B) (Syn.shift J)
      (Syn.shift b) (Syn.shift d) (Syn.shift m) (Syn.shift g) (Syn.shift t) (Syn.shift f)
      (Syn.shift y) (Syn.shift N) (Syn.shift E) (Syn.shift a) (Syn.shift C))

theorem checks (h : Γ ⊢[PRAAx] S.tests X A M B J b d m g t f y N E a C) :
    Γ ⊢[PRAAx] (S.family X).checks X S.raw A M B B J b d m g t f y N E a C := by
  refine .allI (.impI ?_)
  have row := h.allOpen.wk.impE Prf.hyp0
  exact .andI (original_rows X row.andE₁ (width_at _ _ _ _ _ _ _ _))
    (.andI (balanced (check X) blocks S.key S.weight (row_counts row.andE₁)) row.andE₂)

#print axioms row_counts
#print axioms original_rows
#print axioms checks

end PhasePrograms
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
