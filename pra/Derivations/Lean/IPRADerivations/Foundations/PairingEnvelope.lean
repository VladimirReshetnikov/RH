import IPRADerivations.Foundations.SignedWeightedSum
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.Pairing

/-! # Bounding a unary program at a paired input

The quadratic pairing has gaps. A bound on the first projection
still bounds the whole input in terms of the second projection,
even if the input does not encode any pair. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PairingEnvelope

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid
  (scalarAt subst_scalarAt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrice (at_variable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem repack (z : PTm n) :
    Γ ⊢[PRAAx] le z (pairT (fstT z) (sndT z)) := by
  have r : Γ ⊢[PRAAx] le (isqrt z) (fstT z+sndT z) := by
    have e := monus_max (Γ := Γ) (isqrt z) (fstT z)
    exact le_congr (.eqRefl _) (e.eqSymm.eqTrans (add_comm _ _)) (le_add_left _ _)
  have a : Γ ⊢[PRAAx] z ≐ isqrt z * isqrt z + fstT z := eq_add_of_le (isqrt_le z)
  unfold pairT
  refine le_congr a.eqSymm (.eqRefl _) ?_
  ipra_le 𝔞 (isqrt z+fstT z+sndT z)*sl r

def envelope (f : PTm 1) (m x : PTm n) :=
  ap2 (sumF (scalarAt f (var 0))) (succ (pairT m x)) zero

ipra_subst envelope [subst_pairT,subst_ap2]

theorem covers (f : PTm 1) {z m : PTm n} (h : Γ ⊢[PRAAx] lt (fstT z) m) :
    Γ ⊢[PRAAx] le (scalarAt f z) (envelope f m (sndT z)) := by
  have high := Order.lt_succ_of_le (le_trans (repack z)
    (pairT_mono (le_of_lt h) (le_refl (sndT z))))
  simpa only [envelope,inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero] using
    term_le_sum (x := zero) (scalarAt f (var 0)) high

def bound (f m : PTm 1) := envelope f m (var 0)

theorem bound_covers {Δ : List (Fm PTm 1)} (f : PTm 1) {m : PTm 1}
    (h : Δ ⊢[PRAAx] lt (fstT (var 0)) (scalarAt m (sndT (var 0)))) :
    Δ ⊢[PRAAx] le f (scalarAt (bound f m) (sndT (var 0))) := by
  have e := covers f h
  rw [at_variable] at e
  simp only [scalarAt,bound,subst_envelope,Syn.subst_var]
  exact e

#print axioms repack
#print axioms covers
#print axioms bound_covers

end LeanProofs.IPRA.Foundations.PairingEnvelope
