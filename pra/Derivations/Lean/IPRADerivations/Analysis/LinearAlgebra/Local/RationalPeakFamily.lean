import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakEstimates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRow

/-! # Computing all seed units by one primitive recursive term -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

/-- The input program A returns the evaluation matrix for column
index j. The exceptional pair is (n-1,j), before applying the action. -/
def peakFamily (p : OrderProgram) (A : PTm 2) (X r : PTm 1) : PTm 2 :=
  let up (t : PTm 1) : PTm 2 := inst1 t (var 1)
  peakUnit (up p.E) (up p.e) (up p.d) (up p.D) A (up X) (up r)

theorem peakFamily_at (p : OrderProgram) (A : PTm 2) (X r j : PTm 1) :
    inst2 (peakFamily p A X r) j (var 0) =
      peakUnit p.E p.e p.d p.D (inst2 A j (var 0)) X r := by
  simp only [inst2,peakFamily,subst_peakUnit,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {n q G d r X L i j Q R J B v : PTm 1}

theorem PeakTests.family (a : PeakTests M x p g n q r X Q R J B) (A : PTm 2)
    (h : ∀ j, lt j q ∈ theory M x →
      PeakLayout M x g n q (inst2 A j (var 0)) p.d r X (J*Q) (pred n) j) :
    let V := peakFamily p A X r
    SeedUnits M x p V q ∧ ∀ j, lt j q ∈ theory M x →
      SeedEnvelope M x g n q p.d r X (peakConstant p J B * Q) (pred n) j (inst2 V j (var 0)) := by
  constructor
  · intro j hj
    rw [peakFamily_at]
    exact (a.estimates (h j hj)).1
  · intro j hj
    rw [peakFamily_at]
    exact (a.estimates (h j hj)).2

#print axioms peakFamily_at
#print axioms PeakTests.family

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
