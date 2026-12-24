import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerAction

/-! # Normalized eigenrows and tensor products

A locally integral row acts at the requested precision and takes the
value one on the chosen column. Both conditions pass to tensor products. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalKroneckerProduct (matKron integralRect_matKron)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k A B L R X Y m r a b : PTm n}

def unitEigenrow (q k A X m L a : PTm n) :=
  integralRect q L one m ⋏ actsLeft q k A L m one a ⋏
    modAt q k (matMul L X one m one) (identityMat one) one one

ipra_subst unitEigenrow [subst_integralRect,subst_actsLeft,subst_modAt,subst_matMul,subst_identityMat]

theorem unitEigenrow_rem (hq : Γ ⊢[PRAAx] prime q)
    (eq : Γ ⊢[PRAAx] rem a (pw q k) ≐ rem b (pw q k))
    (l : Γ ⊢[PRAAx] unitEigenrow q k A X m L a) :
    Γ ⊢[PRAAx] unitEigenrow q k A X m L b :=
  .andI l.andE₁ (.andI (actsLeft_rem hq l.andE₁ eq l.andE₂.andE₁) l.andE₂.andE₂)

theorem unitEigenrow_id (k : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] unitEigenrow q k (identityMat one) (identityMat one) one (identityMat one) one :=
  .andI (integralRect_identityMat _ _ hq)
    (.andI (actsLeft_id _ _ _ _ hq) (eqAt hq (matMul_id_right _ _ _)))

theorem unitEigenrow_kron (hq : Γ ⊢[PRAAx] prime q) (ib : Γ ⊢[PRAAx] integralRect q B r r)
    (iy : Γ ⊢[PRAAx] integralRect q Y r one)
    (l : Γ ⊢[PRAAx] unitEigenrow q k A X m L a)
    (t : Γ ⊢[PRAAx] unitEigenrow q k B Y r R b) :
    Γ ⊢[PRAAx] unitEigenrow q k (matKron A B m m r r) (matKron X Y m one r one)
      (m*r) (matKron L R one m one r) (a*b) := by
  have int := integralRect_matKron _ _ _ _ _ _ _ hq l.andE₁ t.andE₁
  ipra_rw [one_mul one] at int using [subst_integralRect]
  exact .andI int (.andI (actsLeft_kron_row hq l.andE₁ t.andE₁ ib l.andE₂.andE₁ t.andE₂.andE₁)
    (kron_normalizedAt hq t.andE₁ iy l.andE₂.andE₂ t.andE₂.andE₂))

#print axioms subst_unitEigenrow
#print axioms unitEigenrow_rem
#print axioms unitEigenrow_id
#print axioms unitEigenrow_kron

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
