import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Rank and selection for a filtered rectangle

Test each pair at its row-major index. A valid rank or a retained
pair already implies the rectangle has positive width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredPairs

open_ipra
open FilteredEnumeration (rank sel sel_spec sel_rank rank_lt_size)
open FiniteSetExponential (pair_eta pair_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pick_spec (K : PTm 2) (B D p r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (rank K (B*D) p)) :
    let x := sel K r (B*D) p
    Γ ⊢[PRAAx] lt (quo x D) B ⋏ lt (rem x D) D ⋏
      neg (inst2 K (quo x D*D+rem x D) p ≐ zero) ⋏ (rank K (quo x D*D+rem x D) p ≐ r) := by
  intro x
  have s := sel_spec K hr
  have d := QuotientCoordinates.bounds B D x s.andE₁
  have hd := Common.pos_of_one_le (le_trans (Common.one_le_succ _) d.andE₂)
  refine .andI d.andE₁ (.andI d.andE₂ ?_)
  ipra_rw [← pair_eta hd x] using [subst_inst2,rank,subst_ap2]
  exact s.andE₂

theorem rank_spec (K : PTm 2) (B D p b c : PTm n)
    (hb : Γ ⊢[PRAAx] lt b B) (hc : Γ ⊢[PRAAx] lt c D)
    (hk : Γ ⊢[PRAAx] neg (inst2 K (b*D+c) p ≐ zero)) :
    let r := rank K (b*D+c) p
    let x := sel K r (B*D) p
    Γ ⊢[PRAAx] lt r (rank K (B*D) p) ⋏ (quo x D ≐ b) ⋏ (rem x D ≐ c) := by
  intro r x
  have h := pair_lt hb hc
  have hd := Common.pos_of_one_le (le_trans (Common.one_le_succ c) hc)
  exact .andI (rank_lt_size K h hk) (div_mod_unique_at hd
    ((sel_rank K h hk).eqTrans (congrAdd (mul_comm b D) (.eqRefl c))) hc)

#print axioms pick_spec
#print axioms rank_spec

end LeanProofs.IPRA.Foundations.FilteredPairs
