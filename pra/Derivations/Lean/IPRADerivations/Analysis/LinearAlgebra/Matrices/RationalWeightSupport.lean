import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightReversal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberPermutation

/-! # Reindex just the nonzero weights of one row

The test uses rational equality to zero. In particular, noncanonical
codes for zero cannot impose extra conditions on the change of variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalArgmin (left subst_left rationalEq subst_rationalEq)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPermutationSum (fiberLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W p q : PTm 2} {N k i z u : PTm n}

def liveWeight (W : PTm 2) : PTm 2 :=
  let a := weightAt W (fstT (var 1)) (var 0) (sndT (var 1))
  eqb (left a scalarZero) (left scalarZero a)

theorem liveWeight_at (W : PTm 2) (k i z : PTm n) :
    let a := weightAt W k i z
    Γ ⊢[PRAAx] inst2 (liveWeight W) i (pairT k z) ≐
      eqb (left a scalarZero) (left scalarZero a) := by
  dsimp only
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT k z] (liveWeight W) ≐ _
  simp only [liveWeight,subst_eqb,subst_left,subst_weightAt,subst_scalarZero,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_eqb,subst_left,subst_weightAt]

theorem support_hit (nz : Γ ⊢[PRAAx] neg (rationalEq (weightAt W k i z) scalarZero)) :
    Γ ⊢[PRAAx] inst2 (liveWeight W) i (pairT k z) ≐ zero :=
  (liveWeight_at _ _ _ _).eqTrans (eqb_of_ne nz)

theorem support_nonzero (hit : Γ ⊢[PRAAx] inst2 (liveWeight W) i (pairT k z) ≐ zero) :
    Γ ⊢[PRAAx] neg (rationalEq (weightAt W k i z) scalarZero) := by
  have e := (liveWeight_at (Γ := Γ) W k i z).eqSymm.eqTrans hit
  exact .impI (succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans e.wk))

def weightLaw (W p q : PTm 2) (N k z u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let w := weightAt W (Syn.shift k) (var 0) (Syn.shift z)
    let j := inst2 p (var 0) (Syn.shift u)
    neg (rationalEq w scalarZero) ⟶ lt j (Syn.shift N) ⋏
      rationalEq (weightAt W (Syn.shift k) j (Syn.shift z)) w ⋏
      (inst2 q j (Syn.shift u) ≐ var 0))

ipra_subst weightLaw [Syn.shift_subst,Syn.subst_shift,neg,subst_weightAt,subst_inst2,
  subst_rationalEq,subst_scalarZero]

theorem weightLaw_at (h : Γ ⊢[PRAAx] weightLaw W p q N k z u)
    (hi : Γ ⊢[PRAAx] lt i N)
    (nz : Γ ⊢[PRAAx] neg (rationalEq (weightAt W k i z) scalarZero)) :
    let j := inst2 p i u
    Γ ⊢[PRAAx] lt j N ⋏ rationalEq (weightAt W k j z) (weightAt W k i z) ⋏ (inst2 q j u ≐ i) := by
  ipra_elim h at i with [hi,nz] using [weightLaw,neg,subst_weightAt,subst_inst2,
    subst_rationalEq,subst_scalarZero]

theorem support_law (h : Γ ⊢[PRAAx] weightLaw W p q N k z u) :
    Γ ⊢[PRAAx] fiberLaw (liveWeight W) p q N zero (pairT k z) u := by
  unfold fiberLaw
  ipra_enter [hi,hit] with [h] using [subst_weightLaw,subst_inst2,subst_pairT]
  have nz := support_nonzero hit
  have step := weightLaw_at h hi nz
  have inv := rationalEq_symm step.andE₂.andE₁
  exact .andI step.andE₁ (.andI (support_hit (.impI
    (nz.wk.impE (rationalEq_trans inv.wk Prf.hyp0)))) step.andE₂.andE₂)

#print axioms support_hit
#print axioms support_nonzero
#print axioms support_law

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
