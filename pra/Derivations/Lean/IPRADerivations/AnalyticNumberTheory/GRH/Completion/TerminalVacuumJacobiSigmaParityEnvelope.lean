import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityNativeProgram

/-! An explicit clock-independent natural envelope for all named observation errors in a parity square. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (rowBody row_entry)
open TerminalVacuumJacobiSigmaParityNativeProgram (plane plane_at payload subst_payload)
open TerminalVacuumJacobiSigmaParityCommon (original errorCost cell_error)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def term := rowBody (plane true)
def line : PTm 2 := ap2 (sumF term) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
def total (D x : PTm n) := ap2 (sumF line) D (pairT D x)
ipra_subst total

theorem line_at (D i x : PTm n) :
    Γ ⊢[PRAAx] inst2 line i (pairT D x) ≐ ap2 (sumF term) D (pairT i x) := by
  simp only [inst2,line,subst_ap2,subst_fstT,subst_pairT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp2 _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem local_bound (D x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] le (inst3 (plane true) i j x) (total D x) := by
  have u := term_le_sum term (x := pairT i x) hj
  have v := term_le_sum line (x := pairT D x) hi
  exact le_trans (le_congr (row_entry _ _ _ _) (.eqRefl _) u)
    (le_congr (line_at D i x) (.eqRefl _) v)

def envelope (N d L : PTm n) (a b r s : ZT n) :=
  total (count L) (payload N d L a b r s)
ipra_subst envelope [subst_count,subst_payload]

theorem bound (N d L t u : PTm n) (a b r s : ZT n)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L)) :
    Γ ⊢[PRAAx] le (errorCost N d a b r s ⟨t,L⟩ ⟨u,L⟩) (envelope N d L a b r s) :=
  le_congr (plane_at true N d L t u a b r s) (.eqRefl _) (local_bound _ _ _ _ ht hu)

#print axioms line_at
#print axioms local_bound
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityEnvelope
