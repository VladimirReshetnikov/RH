import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeparatedPair

/-! # Exclude zero matrix terms from positive Hilbert–Schmidt pairings -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalBlockTriangular (zeroMat transpose_zeroMat matMul_zero_left matMul_zero_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_zero)
open RationalPositiveDefiniteInverse (ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B M N : PTm n}

theorem hsInner_zero_left (G H B M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G H (zeroMat M N) B M N ≐ natCode zero := by
  have first := matEq_trans (matMul_congr_right (ratInv H N) N N M (transpose_zeroMat (Γ := Γ) M N))
    (matMul_zero_right _ _ _ _)
  have second := matEq_trans (matMul_congr_left G N M M first) (matMul_zero_left _ _ _ _)
  exact (matTrace_congr_matEq (matEq_trans (matMul_congr_left B N M N second)
    (matMul_zero_left _ _ _ _))).eqTrans (matTrace_zero N)

theorem hsInner_zero_right (G H A M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G H A (zeroMat M N) M N ≐ natCode zero :=
  (matTrace_congr_matEq (matMul_zero_right _ _ _ _)).eqTrans (matTrace_zero N)

theorem nonzero_of_positive_pairing
    (hp : Γ ⊢[PRAAx] neg (rationalLE (hsInner G H A B M N) (natCode zero))) :
    Γ ⊢[PRAAx] neg (matEq A (zeroMat M N) M N) ⋏ neg (matEq B (zeroMat M N) M N) := by
  refine .andI ?_ ?_
  · ipra_enter [z] with [hp]
    have e := (hsInner_congr_matEq (G₁ := G) (G₂ := H) z (matEq_refl B M N)).eqTrans
      (hsInner_zero_left _ _ _ _ _)
    exact hp.impE (rationalLE_congr e.eqSymm (.eqRefl _) (reflexive _))
  ipra_enter [z] with [hp]
  have e := (hsInner_congr_matEq (G₁ := G) (G₂ := H) (matEq_refl A M N) z).eqTrans
    (hsInner_zero_right _ _ _ _ _)
  exact hp.impE (rationalLE_congr e.eqSymm (.eqRefl _) (reflexive _))

#print axioms nonzero_of_positive_pairing

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
