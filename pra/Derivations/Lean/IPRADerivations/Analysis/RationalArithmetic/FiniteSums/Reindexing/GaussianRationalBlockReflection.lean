import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal

/-! Reversing every block of a finite grid changes left endpoints into
right endpoints with an exact index computation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalBlockReflection

open_ipra
open GaussianRationalBlockSums (blockTotal block_body_at sum_blocks)
open GaussianRationalFiniteSum (sum)
open QSumTactics (qsum_read_off)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index (B t : PTm n) : PTm n := monus (succ (quo t B)*B) (rem t B)
ipra_subst index

def reflectedBody (f : PTm 2) : PTm 2 := inst2 f (index (fstT (var 1)) (var 0)) (sndT (var 1))

theorem reflected_at (f : PTm 2) (B t x : PTm n) : Γ ⊢[PRAAx]
    inst2 (reflectedBody f) t (pairT B x) ≐ inst2 f (index B t) x := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT B x] (reflectedBody f) ≐ _
  simp only [reflectedBody, subst_inst2, subst_index, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (by ipra_congr (index (var 0) (var 1) : PTm 2) with [fst_pair B x, .eqRefl t] using [subst_index]) (snd_pair B x)

private theorem reflected_offset (B k r : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] lt r B) :
    Γ ⊢[PRAAx] index B (B*k+r) ≐ succ (B*k+monus B (succ r)) := by
  have chunks := div_mod_unique_at (Common.pos_of_one_le hB) (.eqRefl (B*k+r)) hr
  have split := eq_add_of_le (show Γ ⊢[PRAAx] le r (succ k*B) from
    le_trans (le_of_lt hr) (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B (Common.one_le_succ k))))
  have short := eq_add_of_le (show Γ ⊢[PRAAx] le (succ r) B from hr)
  exact (congrMonus (congrMul (congrSucc chunks.andE₁) (.eqRefl B)) chunks.andE₂).eqTrans
    (by ipra_lc -natEq split +natEq short)

private theorem reflected_panel (f : PTm 2) (B k x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] sum (offB (reflectedBody f)) B (pairT (B*k) (pairT B x)) ≐
      sum (offB (shiftBody f)) B (pairT (B*k) x) := by
  refine Prf.eqTrans ?_ (sum_reverse (offB (shiftBody f)) B (pairT (B*k) x))
  ipra_qsum_congr [hi] with [hB] using [Syn.shift, subst_pairT, GaussianRationalFiniteSumReversal.subst_data, PTm.subst_mul]
  let sh (u : PTm n) := Syn.shift u
  have rhs := (reverse_body_at (Γ := lt (var 0) (sh B) :: Γ.map Fm.shift)
    (offB (shiftBody f)) (var 0) (sh B) (pairT (sh B*sh k) (sh x))).eqTrans
    (qsum_read_off (shiftBody f) (sh B*sh k) (monus (sh B) (succ (var 0))) (sh x) (.eqRefl _))
  rw [inst2_shiftBody] at rhs
  exact ((reflected_at f (sh B) (sh B*sh k+var 0) (sh x)).eqTrans
    (congrInst2 f (reflected_offset (sh B) (sh k) (var 0) hB hi) (.eqRefl _))).eqTrans rhs.eqSymm

/-- A complete grid with its right endpoints listed in reflected order
has the same sum as the original ascending shifted grid. -/
theorem reflected_blocks (f : PTm 2) (B K x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] sum (reflectedBody f) (B*K) (pairT B x) ≐ sum (shiftBody f) (B*K) x := by
  refine (sum_blocks (reflectedBody f) B K (pairT B x)).eqTrans
    (.eqTrans ?_ (sum_blocks (shiftBody f) B K x).eqSymm)
  ipra_qsum_congr [_live] with [hB] using [blockTotal, Syn.shift, subst_pairT]
  let sh (u : PTm n) := Syn.shift u
  exact (block_body_at (reflectedBody f) (sh B) (var 0) (pairT (sh B) (sh x))).eqTrans
    ((reflected_panel f (sh B) (var 0) (sh x) hB).eqTrans (block_body_at (shiftBody f) (sh B) (var 0) (sh x)).eqSymm)

#print axioms reflected_blocks

end LeanProofs.IPRA.Analysis.GaussianRationalBlockReflection
