import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPack

/-! The residue vector decoder is a right inverse to packing on every
bounded word, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem decode_coefficient (p D w j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] coef p (packResidueVector p D (residueWordVector p D w)) j ≐ coef p w j :=
  (pack_residue_vector_at p D _ j hp hj).eqTrans
    ((congrAp2 remF (residue_word_vector_at p D w j hj) (.eqRefl p)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le hp) (coef_lt p w j hp)).andE₂)

theorem pack_decode (p D w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] lt w (pw p D)) :
    Γ ⊢[PRAAx] packResidueVector p D (residueWordVector p D w) ≐ w := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine word_ext pos (pack_residue_vector_lt p D _ pos) hw ?_
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  simpa only [Δ,Syn.shift,subst_packResidueVector,residueWordVector,subst_digitRows] using
    decode_coefficient (Γ := Δ) (Syn.shift p) (Syn.shift D) (Syn.shift w) (var 0)
      (Order.shift_one_le pos).wk Prf.hyp0

#print axioms pack_decode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
