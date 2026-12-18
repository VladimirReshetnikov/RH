import IPRADerivations.Foundations.StructuralRules
import IPRADerivations.Core.Pairing

/-! # Reversible specialization of a derivation

If a second substitution recovers the original variables by provable
equations, the first substitution reflects derivability. In particular
two free variables can be read from the projections of one code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SubstitutionRetraction

open_ipra

theorem reflects {n m : ℕ} {Γ : List (Fm PTm n)} {A : Fm PTm n}
    (σ : Fin n → PTm m) (τ : Fin m → PTm n)
    (recover : ∀ i, Γ ⊢[PRAAx] Syn.subst τ (σ i) ≐ var i) :
    (Γ.map (fun B => B.subst σ) ⊢[PRAAx] A.subst σ) ↔ (Γ ⊢[PRAAx] A) := by
  refine ⟨fun d => ?_,fun d => d.subst σ⟩
  let r := fun i => Syn.subst τ (σ i)
  have back := (d.subst τ).trans (Δ := Γ) (by
    intro B hb
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hb
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
    rw [Fm.subst_subst]
    exact Prf.eqSubst D var r (fun i => (recover i).eqSymm) (by rw [Fm.subst_id]; exact .hyp hD))
  rw [Fm.subst_subst] at back
  simpa only [Fm.subst_id] using Prf.eqSubst A r var recover back

def coordinates : Fin 2 → PTm 1 := ![fstT (var 0),sndT (var 0)]

theorem paired {Γ : List (Fm PTm 2)} {A : Fm PTm 2} :
    (Γ.map (fun B => B.subst coordinates) ⊢[PRAAx] A.subst coordinates) ↔
      (Γ ⊢[PRAAx] A) := by
  apply reflects coordinates (fun _ => pairT (var 0) (var 1))
  intro i
  fin_cases i
  · change Γ ⊢[PRAAx] Syn.subst (fun _ : Fin 1 => pairT (var 0) (var 1)) (fstT (var 0)) ≐ var 0
    rw [subst_fstT,Syn.subst_var]
    exact fst_pair _ _
  · change Γ ⊢[PRAAx] Syn.subst (fun _ : Fin 1 => pairT (var 0) (var 1)) (sndT (var 0)) ≐ var 1
    rw [subst_sndT,Syn.subst_var]
    exact snd_pair _ _

#print axioms reflects
#print axioms paired

end LeanProofs.IPRA.Foundations.SubstitutionRetraction
