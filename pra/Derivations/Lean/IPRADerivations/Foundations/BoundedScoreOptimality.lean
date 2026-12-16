import IPRADerivations.Foundations.BoundedPairMinima

/-! # A lower bound on all eligible scores certifies a capped minimum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minScore_eq_cap {A : BFm (n+1)} {score : PTm (n+1)} {N cap : PTm n}
    (bound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ formula A ⟶
      le (Syn.shift cap) score)) :
    Γ ⊢[PRAAx] cap ≐ minScore A score N cap var := by
  let r := minScore A score N cap var
  refine le_antisymm ?_ (minScore_bound _ _ _ _ _)
  refine .orE (lt_or_le r cap) ?_ .hyp0
  have h : lt r cap :: Γ ⊢[PRAAx] lt r cap := Prf.hyp0
  have found := minScore_hit A score N cap var h
  have up : Syn.up (var : Fin n → PTm n) = var := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [scoreOccurs_at,up,Syn.subst_id,Fm.subst_id,Syn.subst_id] at found
  refine .exE found ?_
  let P := lt (var 0) (Syn.shift N) ⋏ formula A ⋏ score ≐ Syn.shift r
  have hit : P :: (lt r cap :: Γ).map Fm.shift ⊢[PRAAx] P := Prf.hyp0
  have lower := (bound.wk.allOpen.wk.impE hit.andE₁).impE hit.andE₂.andE₁
  simp only [Fm.shift,subst_le]
  exact le_congr (.eqRefl _) hit.andE₂.andE₂ lower

#print axioms minScore_eq_cap

end LeanProofs.IPRA.Foundations.BoundedSyntax
