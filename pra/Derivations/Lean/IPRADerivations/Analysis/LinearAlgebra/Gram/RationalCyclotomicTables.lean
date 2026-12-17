import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicPreimages

/-! # Integral shift and conjugation tables for 1 + Xˢ + ⋯ + Xᵐˢ -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalRowLookup
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i : PTm n}

def power (h s t : PTm n) := image (refs h s) h s (rem t (h+s))

def shiftMatrix (h s t : PTm n) :=
  induced (rotate (h+s) (inverseIndex (h+s) t)) (refs h s) h s

def conjugation (h s : PTm n) := induced (reflect (h+s)) (refs h s) h s

def basis (h s : PTm n) :=
  sequence (shiftMatrix (fstT (var 1)) (sndT (var 1)) (var 0)) h (pairT h s)

ipra_subst power [subst_image,subst_refs,subst_ap2]
ipra_subst shiftMatrix [subst_induced,subst_rotate,subst_inverseIndex,subst_refs]
ipra_subst conjugation [subst_induced,subst_reflect,subst_refs]
ipra_subst basis [subst_sequence,subst_pairT]

theorem basis_at (s : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (basis h s) i ≐ shiftMatrix h s i := by
  refine (sequence_decode _ hi).eqTrans ?_
  simp only [inst2,subst_shiftMatrix,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair h s,snd_pair h s] using [subst_shiftMatrix]

theorem below (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (power h s i) (stdCol h i) h one := by
  have low := lt_of_lt_of_le hi (le_add_right h s)
  unfold power
  ipra_rw [(Division.div_mod_of_lt (cycle_pos h hs) low).andE₂] using [subst_image,subst_matEq]
  exact image_low (ref_valid hs hm) hi

theorem shift_integral (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] integerRect (shiftMatrix h s t) h h :=
  induced_integer (ref_valid hs hm) (rotate_ok _ hs hm)

theorem conjugation_integral (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] integerRect (conjugation h s) h h :=
  induced_integer (ref_valid hs hm) (reflect_ok hs hm)

theorem shift_power (t j : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h s t) (power h s j) h h one) (power h s (t+j)) h one :=
  move_image (ref_valid hs hm) (rotate_ok _ hs hm) (rotate_moves t j (cycle_pos h hs))
    (div_mod_at (cycle_pos h hs)).andE₂ (div_mod_at (cycle_pos h hs)).andE₂

theorem conjugate_power (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h s) (power h s t) h h one)
      (power h s (inverseIndex (h+s) t)) h one :=
  move_image (ref_valid hs hm) (reflect_ok hs hm) (reflect_moves t (cycle_pos h hs))
    (div_mod_at (cycle_pos h hs)).andE₂ (div_mod_at (cycle_pos h hs)).andE₂

#print axioms basis_at
#print axioms below
#print axioms shift_integral
#print axioms conjugation_integral
#print axioms shift_power
#print axioms conjugate_power

end LeanProofs.IPRA.Analysis.RationalCyclotomic
