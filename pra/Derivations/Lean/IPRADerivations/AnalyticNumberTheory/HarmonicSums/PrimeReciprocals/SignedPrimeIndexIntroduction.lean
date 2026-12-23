import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAllIndices
import IPRADerivations.Core.InductionTactic

/-! # Introducing an indexed family from one derivation

An arbitrary code supplies the index through its first projection.
Equality of the second projection with the old parameter transports
every original hypothesis, including hypotheses with quantifiers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SubstitutionRetraction (coordinates)

variable {Γ : List (Fm PTm 1)} {m : PTm 1} {A : Fm PTm 1}

theorem allIndices_of_indexed (h : indexed Γ m ⊢[PRAAx] A) :
    Γ ⊢[PRAAx] allIndices m A := by
  unfold allIndices
  ipra_enter [hy,hi]
  let σ : Fin 1 → PTm 2 := fun _ => var 0
  unfold indexed at h
  refine (h.subst σ).trans ?_
  intro B hb
  obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hc
  rw [Fm.subst_subst]
  refine Prf.eqSubst D (Syn.repl (fstT (var 0))) (fun i => Syn.subst σ (coordinates i)) ?_ ?_
  · intro i
    fin_cases i
    · change _ ⊢[PRAAx] fstT (var 0) ≐ Syn.subst σ (fstT (var 0))
      rw [subst_fstT,Syn.subst_var]
      exact .eqRefl _
    · change _ ⊢[PRAAx] var 1 ≐ Syn.subst σ (sndT (var 0))
      rw [subst_sndT,Syn.subst_var]
      exact hy.eqSymm
  rcases List.mem_cons.mp hd with rfl | rest
  · rw [subst_lt,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
    exact hi
  obtain ⟨E,he,rfl⟩ := List.mem_map.mp rest
  rw [Fm.subst_shift]
  simp only [Syn.repl_succ]
  exact (Prf.hyp he : Γ ⊢[PRAAx] E).shift.wk2

theorem allIndices_iff_indexed :
    (Γ ⊢[PRAAx] allIndices m A) ↔ (indexed Γ m ⊢[PRAAx] A) :=
  ⟨of_allIndices,allIndices_of_indexed⟩

#print axioms allIndices_of_indexed
#print axioms allIndices_iff_indexed

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
