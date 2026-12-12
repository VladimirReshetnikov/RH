import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussFlat

/-! At conductor two, componentwise symmetry makes every word
radical. The direct estimate can therefore use one simultaneous
residue solution in place of any dual probes. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def symmetricForms (T : PTm 2) (d f x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ symmetric T (Syn.shift d) (Syn.shift f) (var 0) (Syn.shift x))

ipra_subst symmetricForms [subst_symmetric,Syn.subst_shift,Syn.shift_subst]

theorem polar_zero (T : PTm 2) (d f b h v x : PTm n) (sym : Γ ⊢[PRAAx] symmetricForms T d f x) :
    Γ ⊢[PRAAx] rem (polar T two d f b h v x) two ≐ zero := by
  refine (congrAp2 remF (contraction T two d f b h v x).eqSymm (.eqRefl _)).eqTrans ?_
  refine (rem_sum_congr _ zero _ zero d (.eqRefl one.succ) ?_).eqTrans
    ((congrAp2 remF (sum_zeroB _ _) (.eqRefl _)).eqTrans (rem_zero _))
  ipra_enter [hj] using [subst_bundle]
  ipra_rw [probe_at]
  have a := at_two T _ _ (Syn.shift b) (Syn.shift v) _ _ (sym.allOpen.wk.impE hj)
  unfold Syn.shift at a
  simp only [inst2,PTm.subst_zero]
  refine (rem_mul_congr (.eqRefl one.succ) (.eqRefl _) (a.eqTrans (rem_zero two).eqSymm)).eqTrans ?_
  ipra_rw [mul_zero]

theorem flat_at_two (A : System) (x : PTm n) (e : Γ ⊢[PRAAx] inst1 A.q x ≐ two)
    (sym : Γ ⊢[PRAAx] symmetricForms A.T (inst1 A.d x) (inst1 A.f x) (inst1 A.z x)) :
    Γ ⊢[PRAAx] A.flat x := by
  unfold System.flat
  ipra_enter [_hh] with [e,sym] using [System.subst_radical,System.subst_size,subst_symmetricForms,subst_inst1]
  unfold System.radical
  ipra_enter [_hu] with [e,sym] using [System.subst_rate,System.subst_size,subst_symmetricForms,subst_inst1]
  unfold System.rate
  ipra_rw [e] using [subst_polar]
  exact polar_zero _ _ _ _ _ _ _ sym

#print axioms polar_zero

#print axioms flat_at_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
