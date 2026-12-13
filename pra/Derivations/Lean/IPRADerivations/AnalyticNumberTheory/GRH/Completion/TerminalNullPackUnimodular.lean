import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDotRead

/-! The full determinant reduces to one at every precision for any
basis satisfying the actual unimodularity invariant at the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_at pack_residue_vector_lt)
open HeckeColengthPackedMinor (width)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pack_det_lift (p D S H A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packResidueVector p D (liftDet p D S H A m) ≐
      packResidueVector p D (liftDet p D S zero A m) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine word_ext pos (pack_residue_vector_lt p D _ pos) (pack_residue_vector_lt p D _ pos) ?_
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hp' : Δ ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Δ,Syn.shift,Fm.shift,Fermat.subst_prime] using hp.shift.wk (ψ := lt (var 0) (Syn.shift D))
  have pos' : Δ ⊢[PRAAx] le one (Syn.shift p) := (Order.shift_one_le pos).wk
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D) := Prf.hyp0
  have eq := lift_det_at (Syn.shift p) (Syn.shift D) (Syn.shift S) (Syn.shift H)
    (Syn.shift A) (Syn.shift m) (var 0) hp' (Order.shift_one_le hD).wk hl
  simp only [Syn.shift,subst_packResidueVector,subst_liftDet,ConciseIPRA.PTm.subst_zero]
  exact (pack_residue_vector_at _ _ _ _ pos' hl).eqTrans
    (eq.eqTrans (pack_residue_vector_at _ _ _ _ pos' hl).eqSymm)

theorem pack_det_one (p D S H A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] unimodular (packet p D S) (tensor p D) A m) :
    Γ ⊢[PRAAx] packResidueVector p D (liftDet p D S H A m) ≐ one := by
  let P := packet p D S
  have eq : Γ ⊢[PRAAx] agrees D (liftDet p D S zero A m) (unit P) := by
    have same : Γ ⊢[PRAAx] agrees (width P) (liftDet p D S zero A m) (unit P) := ha
    have widthEq : Γ ⊢[PRAAx] width P ≐ D := (packet_fields p D S).andE₂
    ipra_rw [widthEq] at same
    exact same
  exact (pack_det_lift p D S H A m hp hD).eqTrans
    ((pack_same p D _ _ (le_trans Common.one_le_two hp.andE₁) eq).eqTrans
      (pack_unit p D S hp hD))

#print axioms pack_det_lift
#print axioms pack_det_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
