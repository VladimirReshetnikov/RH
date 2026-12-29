import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTrace
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Synthetic

/-! # Local integrality of scalar Horner evaluation

Each coefficient enters the Horner table through a scalar matrix.
The table invariant then applies at every partial evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalMatrixScaling (constVec subst_constVec constVec_at scalarMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m d y i s : PTm n}

theorem integralRect_scalarMat (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integral p s) :
    Γ ⊢[PRAAx] integralRect p (scalarMat s m) m m := by
  refine integralRect_diagMat p m (constVec s m) hp ?_
  ipra_enter [hi] with [hs] using [RationalDeterminantPrimeIntegral.subst_integral,subst_constVec]
  exact integral_congr (.eqRefl _) (constVec_at _ _ _ hi).eqSymm hs

def coefficientsIntegral (F : PTm 2) (p d y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift d)) ⟶
    RationalDeterminantPrimeIntegral.integral (Syn.shift p) (inst2 F (var 0) (Syn.shift y)))

ipra_subst coefficientsIntegral [RationalDeterminantPrimeIntegral.subst_integral,
  subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem coefficientsIntegral_at (F : PTm 2) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integral p (inst2 F i y) := by
  ipra_elim hf at i with [Order.lt_succ_of_le hi] using [coefficientsIntegral,
    RationalDeterminantPrimeIntegral.subst_integral,subst_inst2]

theorem scalarBody_integral (F : PTm 2) (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) :
    Γ ⊢[PRAAx] integral (scalarBody F) p m (succ d) (pairT m (pairT d y)) := by
  unfold integral
  ipra_enter [_hj] with [hp,hf] using [subst_prime,subst_coefficientsIntegral,
    subst_integralRect,subst_inst2,subst_pairT]
  ipra_scope j sh _ shifting [m,d,y]
  ipra_rw [scalarBody_at F m' d' y' j] using [subst_integralRect]
  exact integralRect_scalarMat _ hp (coefficientsIntegral_at F hf (Common.monus_le_self d' j))

theorem scalarHorner_integral (F : PTm 2) (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) :
    Γ ⊢[PRAAx] integralRect p (scalarHorner F A m d y i) m m := by
  refine term_integral (succ i) hp (zero_le _) (Common.one_le_succ d) (Common.one_le_succ d)
    (scalarBody_integral F m hp hf) ?_
  unfold integral
  ipra_enter [_hi] with [ha] using [subst_integralRect,subst_inst2]
  exact ha

#print axioms integralRect_scalarMat
#print axioms coefficientsIntegral_at
#print axioms scalarBody_integral
#print axioms scalarHorner_integral

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
