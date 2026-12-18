import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPacking

/-! # A bounded test for independence of a packed column prefix -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_elim all_intro all_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A i t : PTm n}

def data (p N i : PTm n) := pairT p (pairT N i)

ipra_subst data

private def row : PTm 2 :=
  let p := fstT (var 1)
  let N := fstT (sndT (var 1))
  let A := sndT (sndT (var 1))
  eqb (var 0 * eqb (vanishes p N A zero (var 0)) one) zero

private theorem row_at (p N A u : PTm n) :
    Γ ⊢[PRAAx] inst2 row u (data p N A) ≐ eqb (u * eqb (vanishes p N A zero u) one) zero := by
  unfold data
  ipra_eval [row,subst_vanishes]

def keep : PTm 2 :=
  let p := fstT (var 1)
  let N := fstT (sndT (var 1))
  let i := sndT (sndT (var 1))
  allB row (pw p i) (data p N (matrix p N (var 0)))

theorem keep_at (p N i t : PTm n) :
    Γ ⊢[PRAAx] inst2 keep t (data p N i) ≐ allB row (pw p i) (data p N (matrix p N t)) := by
  unfold data
  ipra_eval [keep,allB,subst_matrix,data]

theorem kept (h : Γ ⊢[PRAAx] independent p N (matrix p N t) zero i) :
    Γ ⊢[PRAAx] inst2 keep t (data p N i) ≐ one := by
  refine (keep_at _ _ _ _).eqTrans (all_intro row ?_)
  ipra_enter [hu] with [h] using [subst_independent,subst_data,subst_matrix]
  refine nz_of_one ((row_at _ _ _ _).eqTrans (eqb_of_eq ?_))
  ipra_scope u sh Δ shifting [p,N,t]
  ipra_cases (eq_or_ne (vanishes p' N' (matrix p' N' t') zero u) one) as [eq,ne] with [hu,h]
  · exact mul_eq_zero_of_left (independent_at h hu eq)
  exact mul_eq_zero_of_right (eqb_of_ne ne)

theorem of_kept (h : Γ ⊢[PRAAx] neg (inst2 keep t (data p N i) ≐ zero)) :
    Γ ⊢[PRAAx] independent p N (matrix p N t) zero i := by
  have ok : Γ ⊢[PRAAx] allB row (pw p i) (data p N (matrix p N t)) ≐ one :=
    .orE (all_cases row _ _) (.botE _ (h.wk.impE ((keep_at _ _ _ _).eqTrans .hyp0))) .hyp0
  unfold independent
  ipra_enter [hu,z] with [ok] using [allB,subst_data,subst_matrix,subst_vanishes]
  have test := all_elim row ok hu
  exact (Common.mul_one_right _).eqSymm.eqTrans ((congrMul (.eqRefl _) (eqb_of_eq z).eqSymm).eqTrans
    (eq_of_eqb_ne (.impI (test.wk.impE ((row_at _ _ _ _).eqTrans .hyp0)))))

#print axioms kept
#print axioms of_kept

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
