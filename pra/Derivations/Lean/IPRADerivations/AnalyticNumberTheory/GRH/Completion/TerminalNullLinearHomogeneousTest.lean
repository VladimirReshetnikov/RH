import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousEmpty

/-! Pack the finitely many degree identities into a single quantifier-free
induction statement. -/

set_option autoImplicit false
set_option maxHeartbeats 1440000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (allB one_ne_zero)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarLevel (f : PTm 2) (x N k : PTm n) :=
  GaussianScalarExponentialDiagonal.coefficient (GaussianRationalFiniteSum.sum f N x) k
ipra_subst scalarLevel [GaussianScalarExponentialDiagonal.subst_coefficient,
  GaussianRationalFiniteSum.subst_sum]

def homogeneousTest (f : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let b := fstT (sndT (var 1))
  let N := sndT (sndT (var 1))
  eqb (homogeneous f x b N (var 0)) (scalarLevel f x N (var 0))

def allDegrees (f : PTm 2) (x b N : PTm n) :=
  allB (homogeneousTest f) b (pairT x (pairT b N)) ≐ one
ipra_subst allDegrees

theorem homogeneous_test_at (f : PTm 2) (x b N k : PTm n) :
    Γ ⊢[PRAAx] inst2 (homogeneousTest f) k (pairT x (pairT b N)) ≐
      eqb (homogeneous f x b N k) (scalarLevel f x N k) := by
  ipra_eval [homogeneousTest,subst_eqb,subst_homogeneous,subst_scalarLevel]

theorem all_degrees_at (f : PTm 2) (x b N k : PTm n)
    (h : Γ ⊢[PRAAx] allDegrees f x b N) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] homogeneous f x b N k ≐ scalarLevel f x N k := by
  have pass := Foundations.BoundedReflection.all_elim (homogeneousTest f) h hk
  refine .orE (eq_or_ne (homogeneous f x b N k) (scalarLevel f x N k)) Prf.hyp0 ?_
  exact .botE _ (pass.wk.impE ((homogeneous_test_at _ _ _ _ _).eqTrans (eqb_of_ne Prf.hyp0)))

theorem homogeneous_test_intro (f : PTm 2) (x b N k : PTm n)
    (h : Γ ⊢[PRAAx] homogeneous f x b N k ≐ scalarLevel f x N k) :
    Γ ⊢[PRAAx] neg (inst2 (homogeneousTest f) k (pairT x (pairT b N)) ≐ zero) := by
  have pass := (homogeneous_test_at (Γ := Γ) f x b N k).eqTrans (eqb_of_eq h)
  exact .impI (one_ne_zero _ (pass.wk.eqSymm.eqTrans Prf.hyp0))

theorem homogeneous_diagonal (f : PTm 2) (x b N k v : PTm n)
    (ih : Γ ⊢[PRAAx] allDegrees f x b N) (hk : Γ ⊢[PRAAx] lt k b) (hv : Γ ⊢[PRAAx] lt v (succ k)) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalBlockSums.blockBody (homogeneousBody f)) v (blockInput x b N k) ≐
      inst2 GaussianScalarExponentialDiagonal.termBody v
        (GaussianScalarExponentialDiagonal.data (inst2 f N x) (GaussianRationalFiniteSum.sum f N x) k) := by
  have rem := lt_of_le_of_lt (Common.monus_le_self k v) hk
  refine (homogeneous_block _ _ _ _ _ _ hk ((succ_monus_succ _ _).eqSymm.eqTrans hv)).eqTrans ?_
  exact (qmul_congr (.eqRefl _) (all_degrees_at _ _ _ _ _ ih rem)).eqTrans
    (GaussianScalarExponentialDiagonal.term_at _ _ _ _).eqSymm

theorem homogeneous_step (f : PTm 2) (x b N k : PTm n)
    (ih : Γ ⊢[PRAAx] allDegrees f x b N) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] homogeneous f x b (succ N) k ≐ scalarLevel f x (succ N) k := by
  refine (homogeneous_truncate _ _ _ _ _ hk).eqTrans ?_
  have h := (GaussianRationalFiniteSum.sum_succ (Γ := Γ) f N x).eqTrans
    (GaussianReciprocalHorner.qadd_commutative _ _)
  refine Prf.eqTrans ?_ ((GaussianScalarExponentialDiagonal.diagonal_at_sum _ _ _).eqTrans
    (GaussianScalarExponentialDiagonal.coefficient_congr h.eqSymm (.eqRefl _)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hv] with [ih,hk] using [subst_allDegrees,subst_blockInput,subst_inst2,
    GaussianScalarExponentialDiagonal.subst_data,GaussianRationalFiniteSum.subst_sum]
  exact homogeneous_diagonal _ _ _ _ _ _ ih hk hv

#print axioms homogeneous_diagonal
#print axioms homogeneous_step
#print axioms homogeneous_test_at
#print axioms all_degrees_at
#print axioms homogeneous_test_intro

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
