import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridEstimate

/-! Form the polynomial whose coefficients are weighted column sums.
The weights are natural representatives and need not be reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weightedCoordinate coordinateBody
  coordinate_body_at scalarVector scalar_vector_at)
open VectorJet (residue subst_residue fixedColumn fixed_column_at weights weights_at combine)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (w : PTm 2) (A : PTm 3) : PTm 3 :=
  inst2 w (var 0) (var 2) * A

def evaluated (w : PTm 2) (A : PTm 3) : PTm 3 :=
  inst3 (kernel w A) (var 0) (var 1) (sndT (var 2)) * pw (fstT (var 2)) (var 1)

theorem kernel_at (w : PTm 2) (A : PTm 3) (i j x : PTm n) :
    inst3 (kernel w A) i j x = inst2 w i x * inst3 A i j x := by
  simp only [kernel,inst3,PTm.subst_mul,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem read_row (A : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB A) j (pairT i x) ≐ inst3 A i j x := by
  rw [inst2_rowB]
  exact congrInst3 A (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

theorem read_column (A : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB A) i (pairT j x) ≐ inst3 A i j x := by
  rw [inst2_colB]
  exact congrInst3 A (.eqRefl _) (fst_pair _ _) (snd_pair _ _)

theorem evaluated_at (w : PTm 2) (A : PTm 3) (i j x z : PTm n) :
    Γ ⊢[PRAAx] inst3 (evaluated w A) i j (pairT z x) ≐
      inst3 (kernel w A) i j x * pw z j := by
  rw [inst3]
  simp only [evaluated,PTm.subst_mul,subst_inst3,subst_sndT,subst_fstT,pw,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  exact congrMul (congrInst3 (kernel w A) (.eqRefl i) (.eqRefl j) (snd_pair _ _))
    (congrAp2 powF (.eqRefl j) (fst_pair _ _))

theorem power_term_at (f : PTm 2) (i x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (monomial f) i (pairT z x) ≐ inst2 f i x * pw z i := by
  ipra_eval [monomial]
  exact congrMul (congrInst2 f (.eqRefl i) (snd_pair _ _)) (.eqRefl _)

#print axioms kernel_at
#print axioms read_row
#print axioms read_column
#print axioms evaluated_at
#print axioms power_term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
