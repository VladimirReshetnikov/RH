import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-! # Transpose on a rectangle of encoded table entries -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RectangularTranspose

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open GaussianRationalRowIndependence (subst_transpose transpose_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjointRow (M L i U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    cell (Syn.shift M) (Syn.shift i) (var 0) ≐ cell (Syn.shift L) (var 0) (Syn.shift i))
ipra_subst adjointRow [Syn.subst_shift,Syn.shift_subst,subst_cell]

def adjoint (M L N U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ adjointRow (Syn.shift M) (Syn.shift L) (var 0) (Syn.shift U))
ipra_subst adjoint [Syn.subst_shift,Syn.shift_subst,subst_adjointRow]

theorem adjoint_at (M L N U i j : PTm n)
    (h : Γ ⊢[PRAAx] adjoint M L N U) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] cell M i j ≐ cell L j i := by
  have row : Γ ⊢[PRAAx] adjointRow M L i U := by
    ipra_elim h at i with [hi] using [adjoint,subst_adjointRow]
  ipra_elim row at j with [hj] using [adjointRow,subst_cell]

theorem reverse_adjoint (M L N U : PTm n) (h : Γ ⊢[PRAAx] adjoint M L N U) :
    Γ ⊢[PRAAx] adjoint L M U N := by
  unfold adjoint adjointRow
  ipra_enter [hj,hi] with [h] using [subst_adjoint,subst_cell]
  exact (adjoint_at _ _ _ _ _ _ h hi hj).eqSymm

def flipMatrix (M N U : PTm n) := GaussianRationalRowIndependence.transpose M N U
ipra_subst flipMatrix [subst_transpose]

theorem adjoint_flip (M N U : PTm n) :
    Γ ⊢[PRAAx] adjoint M (flipMatrix M N U) N U := by
  unfold adjoint adjointRow
  ipra_enter [hi,hj] using [subst_cell,subst_flipMatrix]
  exact (transpose_lookup _ _ _ _ _ hj hi).eqSymm

#print axioms subst_adjointRow
#print axioms subst_adjoint
#print axioms adjoint_at
#print axioms reverse_adjoint
#print axioms subst_flipMatrix
#print axioms adjoint_flip

end LeanProofs.IPRA.Analysis.RectangularTranspose
