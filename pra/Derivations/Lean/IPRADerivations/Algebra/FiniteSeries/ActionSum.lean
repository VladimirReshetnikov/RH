import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Applying a fixed coefficient and scalar to every table in a sum -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetActionData (q F R S N a A y : PTm n) := tripleData q F R S N a A y
omit [Coefficients] in
ipra_subst jetActionData [subst_tripleData]

def jetActionBody (f : PTm 2) : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  jetScale (fstT u) (sndT u) (fstT w) (sndT w)
    (jetAct (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (fstT z)
      (inst2 f (var 0) (sndT z)))

theorem jet_action_at (f : PTm 2) (q F R S N a A y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetActionBody f) j (jetActionData q F R S N a A y) ≐
      jetScale q F N a (jetAct q F R S N A (inst2 f j y)) := by
  ipra_eval [jetActionBody,jetActionData,tripleData,subst_jetScale,subst_jetAct,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT N a) (pairT A y))
  ipra_rw [congrInst2 f (.eqRefl j) data.sndE.sndE] using [subst_jetScale,subst_jetAct]

theorem jet_action_sum (f : PTm 2) (q F R S N a A x L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetAct q F R S N A (jetSum f q F N L x)) ≐
      jetSum (jetActionBody f) q F N L (jetActionData q F R S N a A x) := by
  refine jet_sum_action _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] using [subst_jetActionData]
  exact (jet_action_at _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms jet_action_at
#print axioms jet_action_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
