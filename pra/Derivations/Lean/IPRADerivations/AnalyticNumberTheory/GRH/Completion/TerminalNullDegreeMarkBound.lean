import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkDecode

/-! The cutoff retains precisely the monomials of degree at most the target.
Within this range division by the stride returns the true degree and address. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open TerminalFillingKronecker (totalDegree substitutedExponent substituted_exponent_bound)
open MinorSubst (radix_width degreeWord degree_word_of_counts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (d U : PTm n) := address d (pw (succ d) U) (succ d) zero
def level (d U x : PTm n) := quo x (stride d (pw (succ d) U))
def payload (d U x : PTm n) := rem x (stride d (pw (succ d) U))
ipra_subst cutoff [pw,subst_ap2]
ipra_subst level [pw,subst_ap2]
ipra_subst payload [pw,subst_ap2]

theorem address_division (d U k e : PTm n) (he : Γ ⊢[PRAAx] lt e (pw (succ d) U)) :
    let x := address d (pw (succ d) U) k e
    Γ ⊢[PRAAx] level d U x ≐ k ⋏ payload d U x ≐ e := by
  intro x
  have h : Γ ⊢[PRAAx] lt e (stride d (pw (succ d) U)) := lt_of_lt_of_le he (radix_width _ _)
  have eq : Γ ⊢[PRAAx] x ≐ stride d (pw (succ d) U)*k+e := by
    unfold x address
    ipra_ring
  exact div_mod_unique_at (Common.pos_of_one_le (Common.one_le_succ _)) eq h

theorem read_below (d U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) :
    Γ ⊢[PRAAx] lt (readIndex d U i) (cutoff d U) :=
  block_lt _ _ _ _ _ _ (lt_of_lt_of_le hi (radix_width _ _)) (le_refl _)

theorem marked_below (d U A : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A U) d) :
    Γ ⊢[PRAAx] lt (marked d U A) (cutoff d U) :=
  block_lt _ _ _ _ _ _ (lt_of_lt_of_le (substituted_exponent_bound _ _ _ h) (radix_width _ _))
    (Common.succ_le_succ h)

theorem marked_degree_bound (d U A : PTm n) (h : Γ ⊢[PRAAx] lt (marked d U A) (cutoff d U)) :
    Γ ⊢[PRAAx] le (totalDegree A U) d := by
  ipra_cases (lt_or_le d (totalDegree A U)) as [high,low] with [h]
  · have after : lt d (totalDegree A U) :: Γ ⊢[PRAAx] le (cutoff d U) (marked d U A) := by
      unfold cutoff marked address
      ipra_rw [zero_add]
      exact le_trans (mul_le_mul_right _ high) (le_add_left _ _)
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le h after))
  exact low

theorem marked_division (d U A : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A U) d) :
    Γ ⊢[PRAAx] level d U (marked d U A) ≐ totalDegree A U ⋏
      payload d U (marked d U A) ≐ substitutedExponent A (succ d) U :=
  address_division _ _ _ _ (substituted_exponent_bound _ _ _ h)

theorem marked_valid (d U A : PTm n) (h : Γ ⊢[PRAAx] lt (marked d U A) (cutoff d U)) :
    Γ ⊢[PRAAx] degreeWord d U (payload d U (marked d U A)) (level d U (marked d U A)) := by
  have hd := marked_degree_bound _ _ _ h
  have eq := marked_division _ _ _ hd
  exact degree_word_of_counts _ _ _ _ _ eq.andE₂.eqSymm eq.andE₁.eqSymm
    (le_congr eq.andE₁.eqSymm (.eqRefl _) hd)

#print axioms address_division
#print axioms read_below
#print axioms marked_below
#print axioms marked_degree_bound
#print axioms marked_division
#print axioms marked_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
