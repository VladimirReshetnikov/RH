import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-! A Gaussian matrix sum on the row-major quotient and remainder interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFlatMatrixSum

open_ipra
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (row rowFirst)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Linear address `j + B * i` reads column `j` of row `i`. -/
def flatBody (a : PTm 3) : PTm 2 :=
  inst3 a (quo (var 0) (fstT (var 1))) (rem (var 0) (fstT (var 1))) (sndT (var 1))

def flatSum (a : PTm 3) (N B x : PTm n) : PTm n := sum (flatBody a) (B*N) (pairT B x)

theorem flat_body_at (a : PTm 3) (B t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (flatBody a) t (pairT B x) ≐ inst3 a (quo t B) (rem t B) x := by
  simp only [flatBody, inst2, subst_inst3, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst3 a (congrAp2 quoF (.eqRefl t) (fst_pair B x))
    (congrAp2 remF (.eqRefl t) (fst_pair B x)) (snd_pair B x)

private theorem offset_entry (a : PTm 3) (B i j x : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] inst2 (flatBody a) (B*i+j) (pairT B x) ≐ inst3 a i j x := by
  have reads := div_mod_unique_at (Common.pos_of_one_le hB) (.eqRefl (B*i+j)) hj
  exact (flat_body_at a B (B*i+j) x).eqTrans (congrInst3 a reads.andE₁ reads.andE₂ (.eqRefl x))

private theorem offset_row (a : PTm 3) (B i x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] inst2 (blockBody (flatBody a)) i (pairT B (pairT B x)) ≐
      row a i B x := by
  have h : Γ ⊢[PRAAx] sum (offB (flatBody a)) B (pairT (B*i) (pairT B x)) ≐
      row a i B x := by
    ipra_qsum_congr [hj] with [hB] using [GaussianRationalFubini.row, Syn.shift, subst_pairT, PTm.subst_mul]
    let sh (t : PTm n) := Syn.shift t
    exact offset_entry a (sh B) (sh i) (var 0) (sh x) hB hj
  exact (block_body_at _ _ _ _).eqTrans h

/-- Flattening keeps both the actual Gaussian fold and the original matrix entries. -/
theorem flat_eq_row_first (a : PTm 3) (N B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] flatSum a N B x ≐ rowFirst a N B x := by
  refine (sum_blocks (flatBody a) B N (pairT B x)).eqTrans ?_
  ipra_qsum_congr [_live] with [hB] using [GaussianRationalBlockSums.blockTotal, rowFirst, shift_pairT]
  exact offset_row a (Syn.shift B) (var 0) (Syn.shift x) hB

#print axioms flat_eq_row_first

end LeanProofs.IPRA.Analysis.GaussianRationalFlatMatrixSum
