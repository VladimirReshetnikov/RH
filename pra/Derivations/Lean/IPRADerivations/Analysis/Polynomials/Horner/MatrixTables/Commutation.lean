import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Synthetic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-!
# Horner evaluation in the centralizer of a matrix

Only commutation with the fixed matrix W is needed. In particular,
the coefficients need not commute with the evaluation point.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction (commutes subst_commutes commute_zero commute_add commute_mul flip)
open RationalMatrixAlgebra
open private index_lt from IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Integral

variable {n : ℕ} {Γ : List (Fm PTm n)} {m N x A W j : PTm n}

def central (m N x W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    commutes (entry (Syn.shift x) (var 0)) (Syn.shift W) (Syn.shift m))
ipra_subst central [subst_commutes,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem central_at (c : Γ ⊢[PRAAx] central m N x W) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] commutes (entry x j) W m := by
  ipra_specialize c at j as e with [hj] using [central,subst_commutes,subst_entry]
  exact e

theorem point_commutes (t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (c : Γ ⊢[PRAAx] central m N x W) (a : Γ ⊢[PRAAx] commutes A W m) :
    Γ ⊢[PRAAx] commutes (point m N x A t) W m := by
  ipra_binduct t using [subst_commutes,subst_point]
  · have e := point_zero m x A hN
    exact matEq_trans (matMul_congr_left _ _ _ _ e) (matEq_trans (flip (commute_zero _ _))
      (matMul_congr_right _ _ _ _ (matEq_symm e)))
  · ipra_step [ih] with [hN,c,a] using [subst_commutes,subst_point,subst_central]
    ipra_rw [point_step _ _ _ _ hN] using [subst_commutes]
    exact flip (commute_add (flip (central_at c (index_lt _ hN))) (commute_mul (flip ih) (flip a)))

#print axioms central_at
#print axioms point_commutes

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
