import IPRADerivations.Algebra.FiniteAlgebra.RationalBasisProduct
import IPRADerivations.Algebra.FiniteAlgebra.CyclicTensor
import IPRADerivations.DiophantineNumberTheory.ThueGrid

/-! # Multiplication by X^k rotates the coefficients modulo X^m − 1

The output at position (k+j) mod m is the normalized input at j.
The coefficient codes may be noncanonical. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding (subst_basisProductEntry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (recode)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (rem_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rotation_index (m k j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lt (rem (k+j) m) m :=
  (dm (Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)) (k+j)).andE₂

theorem rotation_preimage (m k l : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] rem (k + rem (monus m k + l) m) m ≐ l := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ k) hk)
  have e : Γ ⊢[PRAAx] k + (monus m k + l) ≐ m * one + l :=
    (add_assoc _ _ _).eqSymm.eqTrans
      (congrAdd ((eq_add_of_le (le_of_lt hk)).eqSymm.eqTrans (Common.mul_one_right m).eqSymm) (.eqRefl _))
  exact (rem_add_congr pos (.eqRefl (rem k m))
    (Division.div_mod_of_lt pos (dm pos (monus m k + l)).andE₂).andE₂).eqTrans
      ((congrAp2 remF e (.eqRefl _)).eqTrans
        ((rem_add_mul pos one l).eqTrans (Division.div_mod_of_lt pos hl).andE₂))

theorem rotation_delta (m k j i : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] eqb (rem (k+j) m) (rem (k+i) m) ≐ eqb i j := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  ipra_cases eq_or_ne i j as [same,other] with [pos,hj,hi]
  · have e := congrAp2 remF (congrAdd (.eqRefl k) same) (.eqRefl m)
    exact (eqb_of_eq e.eqSymm).eqTrans (eqb_of_eq same).eqSymm
  · refine (eqb_of_ne (.impI (other.wk.impE ?_))).eqTrans (eqb_of_ne other).eqSymm
    exact (Division.div_mod_of_lt pos.wk hi.wk).andE₂.eqSymm.eqTrans
      ((rem_cancel pos.wk Prf.hyp0.eqSymm).eqTrans (Division.div_mod_of_lt pos.wk hj.wk).andE₂)

theorem cyclic_selects (m k j : PTm n) (hk : Γ ⊢[PRAAx] lt k m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] selectsCoordinate (cyclicTensor m) m k (rem (k+j) m) j := by
  unfold selectsCoordinate
  ipra_enter [hi] with [hk,hj] using [subst_cyclicTensor,subst_basisProductEntry,subst_eqb,rem,subst_ap2]
  exact (cyclic_tensor_at _ _ _ _ hk hi (rotation_index _ _ _ hj)).eqTrans
    (rotation_delta _ _ _ _ hj hi)

theorem cyclic_basis_rotation (m k Y j : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor m) m (rationalBasis m k) Y) (rem (k+j) m) ≐
      recode (entry Y j) :=
  basis_product_select _ _ _ _ _ _ hk (rotation_index m k j hj) hj (cyclic_selects m k j hk hj)

#print axioms rotation_preimage
#print axioms cyclic_selects
#print axioms cyclic_basis_rotation

end LeanProofs.IPRA.Algebra.FiniteAlgebra
