import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIndexIntroduction

/-! # Repeating a formula independent of the index

The second projection recovers the original parameter. When there
is at least one index, the pair with first projection zero recovers
the original derivation from the universal test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra

variable {Γ : List (Fm PTm 1)} {m : PTm 1} {A : Fm PTm 1}

theorem allIndices_of_constant (m : PTm 1) (h : Γ ⊢[PRAAx] A) :
    Γ ⊢[PRAAx] allIndices m (A.subst fun _ => sndT (var 0)) :=
  allIndices_of_indexed (at_index m h)

theorem constant_of_allIndices (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] allIndices m (A.subst fun _ => sndT (var 0))) :
    Γ ⊢[PRAAx] A := by
  unfold allIndices at h
  let t := pairT zero (var 0 : PTm 1)
  have atZero := h.allE t
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_sndT,subst_fstT,Syn.subst_var,
    Syn.inst_zero,Syn.inst_one,Syn.subst_inst_shift,Fm.subst_subst] at atZero
  have lt₀ : Γ ⊢[PRAAx] lt (fstT t) m :=
    lt_congr (fst_pair _ _).eqSymm (.eqRefl _) hm
  have read := (atZero.impE (snd_pair _ _)).impE lt₀
  have back : ∀ i : Fin 1, Γ ⊢[PRAAx] sndT t ≐ var i := by
    intro i
    fin_cases i
    exact snd_pair _ _
  simpa only [Fm.subst_id] using
    Prf.eqSubst A (fun _ => sndT t) var back read

#print axioms allIndices_of_constant
#print axioms constant_of_allIndices

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
