import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedRowRecovery

/-! # A rectangular left inverse for a matrix of Gaussian names

Each inverse row is tested against the original columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedLeftInverse

open_ipra

open GaussianNameEquivalence (crossEquivalent)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianNamedLinearForm (nameF data)
open GaussianNamedMatrixAction (matrix address inputs row)
open GaussianNamedRowRecovery (recovers subst_recovers recover)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverse (g h : PR 2) (u v : PTm 2) (K N y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    recovers g h u v (Syn.shift K) (Syn.shift N) (Syn.shift y) (pairT (var 0) (Syn.shift z)) (var 0))

ipra_subst inverse [Syn.shift_subst,Syn.subst_shift,subst_recovers]

theorem at_row (g h : PR 2) (u v : PTm 2) (K N y z i : PTm n)
    (inv : Γ ⊢[PRAAx] inverse g h u v K N y z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] recovers g h u v K N y (pairT i z) i := by
  ipra_elim inv at i with [hi] using [inverse,subst_recovers]

theorem roundtrip (f g h : PR 2) (t u v : PTm 2) (N K x y z i : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] matrix h v N K z) (inv : Γ ⊢[PRAAx] inverse g h u v K N y z)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] crossEquivalent f (nameF (nameF f g t u) h address v) (inst2 t i x)
      (data K (inputs N x y) (pairT i z)) :=
  recover f g h t u v N K x y (pairT i z) i hf hg (row h v N K z i hh hi) hi
    (at_row g h u v K N y z i inv hi)

#print axioms at_row
#print axioms roundtrip

end LeanProofs.IPRA.Analysis.GaussianNamedLeftInverse
