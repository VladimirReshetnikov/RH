import IPRADerivations.Algebra.QuadraticTensorEvaluation

/-! # Recovering a norm from two columns

Suppose a coefficient functional sends 1 to u and ω to v,
where ω² = ω − 1. For A + Bω its two multiplication columns
read uA + vB and vA + (v−u)B. Combining those columns with
the coefficients of the conjugate recovers the norm. An
extra common factor accounts for selecting a diagonal block. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Algebra.QuadraticTensorNorm

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.QBody (congr_trans congr_of_eq congr_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (A B : QT n) (s u v : ZT n) :=
  scale s (QT.add (scale u A) (scale v B))

def contract (T : PTm n) (A B X Y : QT n) :=
  let m := QT.mul (-ZT.ofNat T) (ZT.ofNat one)
  let c := QT.conj (ZT.ofNat one)
  QT.add (m X (QT.add (c A) (c B))) (m Y (QT.neg (c B)))

theorem contract_eq (T : PTm n) (A B X Y : QT n) (s u v : ZT n)
    (hx : Γ ⊢[PRAAx] QT.eqFm X (column A B s u v))
    (hy : Γ ⊢[PRAAx] QT.eqFm Y (column A B s v (v-u))) :
    Γ ⊢[PRAAx] QT.eqFm (contract T A B X Y)
      (scale s (expansion T A B u v (u-v) u)) := by
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [contract,expansion,QT.mul,scale,QT.add,QT.neg,ZT.toZ_mul,ZT.toZ_add,
      ZT.toZ_sub,ZT.toZ_neg,ZT.toZ_eq hx.andE₁,ZT.toZ_eq hx.andE₂,
      ZT.toZ_eq hy.andE₁,ZT.toZ_eq hy.andE₂,column] <;> ring

theorem contract_norm (T K : PTm n) (A B X Y : QT n) (s u v e : ZT n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] normValue T K A B e)
    (hx : Γ ⊢[PRAAx] QT.eqFm X (column A B s u v))
    (hy : Γ ⊢[PRAAx] QT.eqFm Y (column A B s v (v-u))) :
    Γ ⊢[PRAAx] QBody.congr (contract T A B X Y) (scale s (QT.ofInt (e*u))) K :=
  congr_trans (congr_of_eq hk (contract_eq T A B X Y s u v hx hy))
    (congr_scale s hk (read_norm T K A B u v (u-v) u e hk
      (by apply ZT.derive; simp [ZT.toZ_add,ZT.toZ_sub]) (ZT.eq_refl u) h))

#print axioms contract_eq
#print axioms contract_norm

end LeanProofs.IPRA.Algebra.QuadraticTensorNorm
