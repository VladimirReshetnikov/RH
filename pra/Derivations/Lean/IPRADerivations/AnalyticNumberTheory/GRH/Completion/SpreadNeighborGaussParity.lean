import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussScreenDensity

/-! A limitation at conductor two. A symmetric integral row and its
transpose give twice the same residue. Thus a chosen coordinate
having symmetric rows in every trace component cannot have a dual
polar probe at this conductor. Its contribution still needs a
separate argument in the global comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def symmetricAt (A d j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    residue (cell (Syn.shift A) (Syn.shift j) (var 0)) two ≐
      residue (cell (Syn.shift A) (var 0) (Syn.shift j)) two)

def symmetric (T : PTm 2) (d f j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    symmetricAt (trace T (var 0) (Syn.shift x)) (Syn.shift d) (Syn.shift j))

ipra_subst symmetricAt [subst_cell,subst_residue,Syn.subst_shift,Syn.shift_subst]
ipra_subst symmetric [subst_trace,subst_symmetricAt,Syn.subst_shift,Syn.shift_subst]

theorem even_row (A d v j : PTm n) (h : Γ ⊢[PRAAx] symmetricAt A d j) :
    Γ ⊢[PRAAx] linear A two d v j ≐ backward A two d v j := by
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_rowData]
  ipra_rw [coefficient_at,transposed_at]
  exact congrMul (h.allOpen.wk.impE hi) (.eqRefl _)

theorem at_two (T : PTm 2) (d f b v j x : PTm n) (h : Γ ⊢[PRAAx] symmetric T d f j x) :
    Γ ⊢[PRAAx] rem (field T two d f b v x j) two ≐ zero := by
  refine (rem_sum_congr _ zero _ zero f (.eqRefl one.succ) ?_).eqTrans
    ((congrAp2 remF (sum_zeroB _ _) (.eqRefl _)).eqTrans (rem_zero _))
  ipra_enter [hℓ] using [subst_bundle]
  ipra_rw [field_at]
  have a := even_row _ _ (Syn.shift v) _ (h.allOpen.wk.impE hℓ)
  unfold Syn.shift at a
  unfold component both
  ipra_rw [a]
  simp only [inst2,PTm.subst_zero]
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_add_mul' (q :=
    digit two (Syn.shift b) (var 0)*backward (trace T (var 0) (Syn.shift x)) two
      (Syn.shift d) (Syn.shift v) (Syn.shift j)) (.eqRefl one.succ))
  unfold Syn.shift
  ipra_ring

theorem no_dual (A : System) (V : PTm 2) (j x : PTm n)
    (q : Γ ⊢[PRAAx] inst1 A.q x ≐ two)
    (hj : Γ ⊢[PRAAx] lt j (width (inst1 A.f x)))
    (h : Γ ⊢[PRAAx] symmetric A.T (inst1 A.d x) (inst1 A.f x) j (inst1 A.z x)) :
    Γ ⊢[PRAAx] neg (probe A V j x) := by
  refine .impI ?_
  have t := checked_probe A V j j x hj.wk Prf.hyp0
  dsimp only [terminalList,Complement.effect] at t
  have u := q.wk (ψ := probe A V j x)
  ipra_rw [u,eqb_of_eq (.eqRefl j)] at t using [subst_field]
  exact succ_ne_zero ((Euler.rem_small (le_refl two) (le_refl two)).eqSymm.eqTrans
    (t.eqSymm.eqTrans (at_two _ _ _ _ _ _ _ h.wk)))

#print axioms at_two
#print axioms no_dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
