import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerExtension

/-! # Linear maps for a specified action of scalars on coordinate columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {K L T X Y q h : PTm n}

/-- K acts on the target coordinates, L on the source coordinates. -/
def respects (K L X q h : PTm n) :=
  matEq (matMul X L q q (q*h)) (extend K X q q q h) q (q*h)

ipra_subst respects [subst_matEq,subst_matMul,subst_extend]

theorem respects_mul (x : Γ ⊢[PRAAx] respects K L X q h)
    (y : Γ ⊢[PRAAx] respects L T Y q h) :
    Γ ⊢[PRAAx] respects K T (matMul X Y q q q) q h :=
  matEq_trans (matMul_assoc X Y T q q q (q*h))
    (matEq_trans (matMul_congr_right X q q (q*h) y) (extend_intertwine Y q x))

theorem respects_congr (x : Γ ⊢[PRAAx] respects K L X q h) (e : Γ ⊢[PRAAx] matEq X Y q q) :
    Γ ⊢[PRAAx] respects K L Y q h :=
  matEq_trans (matMul_congr_left L q q (q*h) (matEq_symm e)) (matEq_trans x (extend_congr K q h e))

theorem fixed_extension {Z t : PTm n} (x : Γ ⊢[PRAAx] respects K L X q h)
    (f : Γ ⊢[PRAAx] matEq (matMul X Z q q t) Z q t) :
    Γ ⊢[PRAAx] matEq (matMul X (extend L Z q q t h) q q (t*h)) (extend K Z q q t h) q (t*h) :=
  matEq_trans (extend_intertwine Z t x) (extend_congr K q h f)

#print axioms respects_mul
#print axioms fixed_extension

end LeanProofs.IPRA.Analysis.RationalSplitColumn
