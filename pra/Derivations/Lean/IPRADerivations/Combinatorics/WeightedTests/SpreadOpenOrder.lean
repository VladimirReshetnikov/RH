import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenConstants

/-! # Read the place table at a specified rank, order, prime and base -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace PlaceTable

variable {y f ρ k N b : PTm n}

def matchesAt (s : PlaceTable) (y ρ k N b : PTm n) :=
  inst1 s.rank y ≐ ρ ⋏ inst1 s.order y ≐ k ⋏ inst1 s.prime y ≐ N ⋏ inst1 s.base y ≐ b

ipra_subst matchesAt [subst_inst1]

theorem evaluate (s : PlaceTable)
    (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k)
    (hn : Γ ⊢[PRAAx] le one N)
    (cap : Γ ⊢[PRAAx] le N (pw b (num 60*succ ρ)))
    (read : Γ ⊢[PRAAx] s.matchesAt y ρ k N b)
    (data : Γ ⊢[PRAAx] s.inputs f y) :
    Γ ⊢[PRAAx] le one (ap2 (prodF s.bottom) f y) ⋏ le one (ap2 (prodF s.degree) f y) ⋏
      le one (ap2 (prodF (s.frame columnNum)) f y) ⋏
      placeCosts s.top s.degree s.bottom s.unit s.count
        (s.frame columnDen) (s.frame columnNum) y f (succ ρ) k b := by
  unfold matchesAt at read
  ipra_rcases read as ⟨rank,order,prime,base⟩
  have hn' := le_congr (.eqRefl _) prime.eqSymm hn
  have pos := s.positive hn' data
  refine .andI pos.andE₁ (.andI pos.andE₂.andE₁ (.andI pos.andE₂.andE₂ ?_))
  ipra_rw [← rank,← order,← base] using [subst_placeCosts]
  refine s.costs (le_congr (.eqRefl _) base.eqSymm hb) (le_congr (.eqRefl _) order.eqSymm hk)
    hn' ?_ data
  unfold width
  ipra_rw [prime,rank,base]
  exact cap

#print axioms evaluate

end PlaceTable
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
