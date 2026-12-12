import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldAccepted

/-! The least unit root of each accepted word is the leader
of its own orbit. At that leader the polynomial search returns
the word itself. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive

open_ipra exports
open WordField (evaluation valid generator subst_valid subst_generator)
open Totient (totBody inst2_tot phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H g w : PTm n}

theorem tag_leader (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (hw : Γ ⊢[PRAAx] accepted p d H g w) :
    let a := tag p d H g w
    Γ ⊢[PRAAx] leader p (WordField.size p d) d a ≐ a := by
  intro a
  let m := WordField.size p d
  ipra_obtain ⟨ha,u,z⟩ := accepted_root hw
  have hd := h.andE₂.andE₁
  ipra_obtain ⟨hb,v,_⟩ := leader_unit p m d a (WordField.cardinality h) hd ha u
  ipra_obtain ⟨_,e⟩ := slot_at _ _ _ _ _ (leader_at p m d a hd ha).andE₂
  have t := WordField.OrbitRead.rotated h hg z _ e
  have b : Γ ⊢[PRAAx] inst2 totBody (leader p m d a) m ≐ one := by
    rw [inst2_tot]
    exact eqb_of_eq v
  refine le_antisymm (least _ _ _ _ _ (orbit_refl _ _ _ _ hd ha)) ?_
  exact (root_yes evaluation m w (WordField.args p d H g) _ hb b
    ((WordField.evaluate _ _ _ _ _ _).eqTrans t)).andE₂

theorem search_returns (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (hw : Γ ⊢[PRAAx] accepted p d H g w) :
    Γ ⊢[PRAAx] inst2 polynomial (tag p d H g w) (WordField.args p d H g) ≐ w := by
  have a := initial_of_descent h hg (accepted_root hw).andE₁ (tag_leader h hg hw) (word_exists h _ _)
  exact (WordField.OrbitRead.unique (realizes_root h hg hw) a.andE₁
    ((WordField.evaluate _ _ _ _ _ _).eqSymm.eqTrans a.andE₂.andE₁)).eqSymm

#print axioms tag_leader
#print axioms search_returns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive
