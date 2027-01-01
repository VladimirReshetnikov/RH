import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations

/-! Transport a scaled matrix identity through a pair of intertwining
operators. No nonvanishing assumption on either scale is required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open SpreadMatrixTrace (same subst_same assoc chain flip post pre)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m l k p q A V S c e : PTm n}

/-- Apply p to the output columns and q to the input columns. -/
theorem intertwined_columns
    (comm : Γ ⊢[PRAAx] same (rightMap p A m m l) (rightMap A q m l l) m l)
    (h : Γ ⊢[PRAAx] same (matScale c V m k) (matScale e (rightMap A S m l k) m k) m k) :
    Γ ⊢[PRAAx] same (matScale c (rightMap p V m m k) m k)
      (matScale e (rightMap A (rightMap q S l l k) m l k) m k) m k := by
  refine chain (flip (rightMap_scale_right c p V m m k)) (chain (pre p m h) ?_)
  refine chain (rightMap_scale_right e p _ m m k) (matScale_congr (.eqRefl e) ?_)
  exact chain (flip (assoc p A S m m l k)) (chain (post S k comm) (assoc A q S m l l k))

/-- A common commuting projection preserves the relation for any number of columns. -/
theorem projected_column
    (comm : Γ ⊢[PRAAx] rightMap p A m m m ≐ rightMap A p m m m)
    (h : Γ ⊢[PRAAx] same (matScale c V m k) (matScale e (rightMap A S m m k) m k) m k) :
    Γ ⊢[PRAAx] same (matScale c (rightMap p V m m k) m k)
      (matScale e (rightMap A (rightMap p S m m k) m m k) m k) m k := by
  refine intertwined_columns ?_ h
  ipra_rw [comm] using [subst_same]
  exact same_refl _ _ _

open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)

theorem matScale_comm (c z V m k : PTm n) :
    Γ ⊢[PRAAx] same (matScale c (matScale z V m k) m k)
      (matScale z (matScale c V m k) m k) m k :=
  chain (matScale_mul c z V m k) (chain
    (matScale_congr (qmul_commutative c z) (same_refl V m k)) (flip (matScale_mul z c V m k)))

/-- Scale the left factor of one product and the right factor of the other.
The products can have different inner dimensions. -/
theorem scale_columns {B r : PTm n} (z : PTm n)
    (h : Γ ⊢[PRAAx] same (matScale c (rightMap B V m l k) m k)
      (matScale e (rightMap A S m r k) m k) m k) :
    Γ ⊢[PRAAx] same (matScale c (rightMap (matScale z B m l) V m l k) m k)
      (matScale e (rightMap A (matScale z S r k) m r k) m k) m k := by
  refine chain (matScale_congr (.eqRefl c) (rightMap_scale_left z B V m l k)) ?_
  refine chain (matScale_comm c z _ m k) (chain (matScale_congr (.eqRefl z) h) ?_)
  exact chain (matScale_comm z e _ m k)
    (matScale_congr (.eqRefl e) (flip (rightMap_scale_right z A S m r k)))

#print axioms matScale_comm
#print axioms scale_columns
#print axioms intertwined_columns
#print axioms projected_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra
