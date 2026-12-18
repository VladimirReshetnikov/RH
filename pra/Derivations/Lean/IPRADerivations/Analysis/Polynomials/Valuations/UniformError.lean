import IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.SubstCommand

/-! # Summing inequalities with the same additive error -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {x y K i e : PTm n}

def valUniformError (f g : PTm 2) (x y K e : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    valLE (inst2 f (var 0) (Syn.shift x)) (valAdd (inst2 g (var 0) (Syn.shift y)) (Syn.shift e)))
ipra_subst valUniformError [subst_valLE,subst_inst2,subst_valAdd,Syn.subst_shift,Syn.shift_subst]

theorem valUniformError_at (a : Γ ⊢[PRAAx] valUniformError f g x y K e) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] valLE (inst2 f i x) (valAdd (inst2 g i y) e) := by
  ipra_elim a at i with [hi] using [valUniformError,subst_valLE,subst_inst2,subst_valAdd]

private def withError (g : PTm 2) : PTm 2 :=
  valAdd (inst2 g (var 0) (fstT (var 1))) (sndT (var 1))

private theorem withError_at (g : PTm 2) (i y e : PTm n) :
    Γ ⊢[PRAAx] inst2 (withError g) i (pairT y e) ≐ valAdd (inst2 g i y) e := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT y e] (withError g) ≐ _
  simp only [withError,subst_valAdd,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_valAdd,subst_inst2]

theorem valSum_uniform_error (a : Γ ⊢[PRAAx] valUniformError f g x y K e) :
    Γ ⊢[PRAAx] valLE (valSum f K x) (valAdd (valSum g K y) (valNatMul K e)) := by
  have b := valSum_const (Γ := Γ) (var 1) K e e (by
    ipra_enter [hi] using [subst_valEq,subst_inst2]
    exact valEq_refl _)
  have d := valSum_add (Γ := Γ) g (var 1) (withError g) K y e (pairT y e) (by
    ipra_enter [hi] using [subst_valEq,subst_inst2,subst_valAdd]
    exact valEq_of_eq (withError_at _ _ _ _))
  refine valLE_trans (valSum_mono _ _ _ _ _ ?_)
    (valLE_trans d.andE₁ (valAdd_mono (valLE_refl _) b.andE₁))
  ipra_enter [hi] with [a] using [subst_valUniformError,subst_valLE,subst_inst2]
  exact valLE_trans (valUniformError_at a hi) (valEq_of_eq (withError_at _ _ _ _)).andE₂

#print axioms valUniformError_at
#print axioms valSum_uniform_error

end LeanProofs.IPRA.Analysis.Polynomials.Valuations
