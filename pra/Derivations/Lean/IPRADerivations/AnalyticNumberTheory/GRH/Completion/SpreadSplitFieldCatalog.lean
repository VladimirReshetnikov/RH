import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldLeader

/-! Enumerate the searched polynomials once per unit-orbit
leader. Each accepted word occurs in this shorter list at
the rank of its first root. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive

open_ipra exports
open WordField (evaluation valid generator subst_valid subst_generator)
open Totient (totBody inst2_tot phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def catalog : PTm 2 :=
  let p := fstT (var 1)
  let m := fstT (sndT (var 1))
  let d := fstT (sndT (sndT (var 1)))
  let z := sndT (sndT (sndT (var 1)))
  inst2 polynomial (label canonical (pw p d) m (params p m d) (var 0)) z

private theorem arbitrary (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 polynomial i z ≐
      search evaluation (pw (fstT z) (fstT (sndT z))) (WordField.size (fstT z) (fstT (sndT z))) z i := by
  ipra_eval [polynomial,subst_search,WordField.subst_size]

theorem catalog_at (p m d z i : PTm n) :
    Γ ⊢[PRAAx] inst2 catalog i (args p m d z) ≐
      inst2 polynomial (label canonical (pw p d) m (params p m d) i) z := by
  unfold args
  ipra_eval [catalog,subst_inst2,subst_label,subst_params]
  exact (arbitrary _ _).eqSymm

variable {p d H g w : PTm n}

theorem catalog_hit (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (hw : Γ ⊢[PRAAx] accepted p d H g w) :
    let m := WordField.size p d
    let z := WordField.args p d H g
    Γ ⊢[PRAAx] inst2 (listed catalog) w (pairT (population p m d) (args p m d z)) ≐ one := by
  intro m z
  let a := tag p d H g w
  ipra_obtain ⟨ha,u,_⟩ := accepted_root hw
  have e := (canonical_at p m d a).eqTrans (tag_leader h hg hw)
  have bound := lt_of_lt_of_le ha (Common.monus_le_self _ _)
  ipra_obtain ⟨hi,readback⟩ := position_of canonical _ m (params p m d) a ha u
    (lt_congr e.eqSymm (.eqRefl _) bound)
  exact hit catalog _ _ _ _ hi ((catalog_at _ _ _ _ _).eqTrans
    ((congrInst2 polynomial (readback.eqTrans e) (.eqRefl _)).eqTrans (search_returns h hg hw)))

#print axioms catalog_at
#print axioms catalog_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive
