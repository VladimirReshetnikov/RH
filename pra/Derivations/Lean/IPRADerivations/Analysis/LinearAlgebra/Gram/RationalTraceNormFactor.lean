import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorConjugates

/-! # Norm factors along a tower of trace orders

A trace factor stores both multiplication matrices. Scalar
extension repeats the action on each copy of the smaller order
and preserves the norm and the conjugation relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalNormRows (conjugatePair subst_conjugatePair pair subst_pair repeat_pair)

structure TraceFactor (n : ℕ) where
  base : TraceOrder n
  action : PTm n
  bar : PTm n

namespace TraceFactor

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : TraceOrder n} {P : TraceFactor n} {k h : PTm n}

def valid (P : TraceFactor n) (k : PTm n) :=
  let T := P.base
  T.valid ⋏ pair P.action P.bar T.dim k ⋏ conjugatePair T.E T.a T.C T.dim P.action P.bar

def extend (A : TraceOrder n) (P : TraceFactor n) : TraceFactor n :=
  ⟨A.tensor P.base,A.extendMatrix P.base P.action,A.extendMatrix P.base P.bar⟩

theorem extend_valid (ha : Γ ⊢[PRAAx] A.valid) (v : Γ ⊢[PRAAx] P.valid k) :
    Γ ⊢[PRAAx] (extend A P).valid k :=
  .andI (TraceOrder.tensor_valid ha v.andE₁) (.andI (repeat_pair A.dim v.andE₂.andE₁)
    (TraceOrder.tensor_conjugates ha v.andE₁ v.andE₂.andE₂))

theorem valid_at (v : Γ ⊢[PRAAx] P.valid k) (e : Γ ⊢[PRAAx] P.base.dim ≐ h) :
    let T := P.base
    Γ ⊢[PRAAx] pair P.action P.bar h k ⋏ conjugatePair T.E T.a T.C h P.action P.bar := by
  ipra_rw [← e] using [subst_pair,subst_conjugatePair]
  exact v.andE₂

#print axioms extend_valid
#print axioms valid_at

end TraceFactor

end LeanProofs.IPRA.Analysis.RationalMetricGraph
