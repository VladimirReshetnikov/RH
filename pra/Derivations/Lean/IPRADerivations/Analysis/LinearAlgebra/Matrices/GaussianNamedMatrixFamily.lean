import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedInverseBox
import IPRADerivations.Core.SpecializeTactic

/-! # Uniform inverse bounds for a family of named matrices

Each phase has its own matrix and left inverse. Summing the budgets
of all inverse matrices gives one bound that works for every phase,
independently of how many vectors use that phase. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedMatrixFamily

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianNamedInverseBox (budget subst_budget)
open GaussianNamedLeftInverse (inverse subst_inverse)
open GaussianNamedMatrixAction (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valid (g h : PR 2) (u v : PTm 2) (m K N y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    matrix g u (Syn.shift K) (Syn.shift N) (entry (Syn.shift y) (var 0)) ⋏
    matrix h v (Syn.shift N) (Syn.shift K) (entry (Syn.shift z) (var 0)) ⋏
    inverse g h u v (Syn.shift K) (Syn.shift N)
      (entry (Syn.shift y) (var 0)) (entry (Syn.shift z) (var 0)))

private def phaseCost (h : PR 2) (v : PTm 2) : PTm 2 :=
  let p := sndT (var 1)
  budget h v (fstT (var 1)) (fstT p) (entry (sndT p) (var 0))

def cost (h : PR 2) (v : PTm 2) (m K N z : PTm n) :=
  ap2 (sumF (phaseCost h v)) m (pairT K (pairT N z))

ipra_subst valid [Syn.subst_up_shift,subst_matrix,subst_inverse,subst_entry]
ipra_subst cost

theorem budget_le_cost (h : PR 2) (v : PTm 2) (m K N z i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (budget h v K N (entry z i)) (cost h v m K N z) := by
  have read : Γ ⊢[PRAAx] inst2 (phaseCost h v) i (pairT K (pairT N z)) ≐
      budget h v K N (entry z i) := by
    ipra_eval [phaseCost,subst_budget,subst_entry]
  exact le_congr read (.eqRefl _) (term_le_sum (phaseCost h v) (x := pairT K (pairT N z)) hi)

theorem at_phase (g h : PR 2) (u v : PTm 2) (m K N y z i : PTm n)
    (ok : Γ ⊢[PRAAx] valid g h u v m K N y z) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] matrix g u K N (entry y i) ⋏ matrix h v N K (entry z i) ⋏
      inverse g h u v K N (entry y i) (entry z i) ⋏
      le (budget h v K N (entry z i)) (cost h v m K N z) := by
  ipra_specialize ok at i as phase with [hi] using [valid,subst_matrix,subst_inverse,subst_entry]
  ipra_rcases phase as ⟨hg,hh,inv⟩
  exact .andI hg (.andI hh (.andI inv (budget_le_cost h v m K N z i hi)))

#print axioms budget_le_cost
#print axioms at_phase

end LeanProofs.IPRA.Analysis.GaussianNamedMatrixFamily
