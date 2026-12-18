import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.GroupUniform
import IPRADerivations.Analysis.Polynomials.Valuations.UniformError

/-!
# A common precision for the twist evaluations and the generator sum

Choose the initial slope 1/(2Cs₀) and allow a further 1/(2C)
during specialization. An original cost at most βᵢ+1/(2C)
then yields the final bound βᵢ+1/C. The total initial bound
B+K is fixed once the K target values sum to at most B.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicTwists

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicMultivariate (source subst_source sourceCosts sourceCosts_at sourceSum sourceCost
  polynomial original responses responses_at groupCost)
open RationalMatrixHorner (input input_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s s₀ d K M C B R T k j : PTm n}

def denominator (s₀ C : PTm n) := two*C*s₀
ipra_subst denominator

def half (C : PTm n) := valFin one (two*C)
ipra_subst half [subst_valFin]

def targetSum (T K : PTm n) := valSum input K T
ipra_subst targetSum [subst_valSum]

def sources (p U m H D s d K T C : PTm n) :=
  valUniformError sourceCosts input (source p U m H D s d) T K (half C)
ipra_subst sources [subst_valUniformError,subst_source,subst_half]

theorem sources_at (a : Γ ⊢[PRAAx] sources p U m H D s d K T C) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valLE (sourceCost p U m H (polynomial D k) (original D k) s d)
      (valAdd (entry T k) (half C)) := by
  have b := valUniformError_at a hk
  ipra_rw [sourceCosts_at,input_at] at b using [subst_valLE,subst_valAdd]
  exact b

theorem twice_pos (hC : Γ ⊢[PRAAx] le one C) : Γ ⊢[PRAAx] le one (two*C) :=
  Common.one_le_mul _ _ Common.one_le_two hC

theorem denominator_pos (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le one (denominator s₀ C) :=
  Common.one_le_mul _ _ (twice_pos hC) hs

theorem radius_sum (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] valEq (valFin (s₀*one) (denominator s₀ C)) (half C) :=
  valEq_valFin _ _ _ _ (denominator_pos hs hC) (twice_pos hC) (by unfold denominator; ipra_ring)

theorem add_halves (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] valEq (valAdd (half C) (half C)) (valFin one C) :=
  valEq_trans (CyclotomicAverage.same_denominator one one (twice_pos hC))
    (valEq_valFin _ _ _ _ (twice_pos hC) hC (by ipra_ring))

theorem initial_budget (hC : Γ ⊢[PRAAx] le one C) (a : Γ ⊢[PRAAx] sources p U m H D s d K T C)
    (b : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one)) :
    Γ ⊢[PRAAx] valLE (sourceSum p U m H D s d K) (valFin (B+K) one) := by
  have e := valNatMul_valFin K one (twice_pos hC)
  have q := valLE_valFin (Γ := Γ) (K*one) (two*C) K one (twice_pos hC) (le_refl _)
    (by ipra_le 𝔞 K * sl (twice_pos hC))
  exact valLE_trans (valSum_uniform_error a) (valLE_trans
    (valAdd_mono b (valLE_trans e.andE₁ q)) (CyclotomicAverage.same_denominator _ _ (le_refl _)).andE₁)

theorem response_bound (hC : Γ ⊢[PRAAx] le one C) (a : Γ ⊢[PRAAx] sources p U m H D s d K T C)
    (e : Γ ⊢[PRAAx] responses p U m H D s d K M R (two*C))
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] valLE (groupCost p U m H (polynomial D k) s d R j)
      (valAdd (entry T k) (valFin one C)) :=
  valLE_trans (responses_at e hk hj b) (valLE_trans (valAdd_mono (sources_at a hk) (valLE_refl _))
    (valLE_trans (valAdd_assoc _ _ _).andE₁ (valAdd_mono (valLE_refl _) (add_halves hC).andE₁)))

#print axioms sources_at
#print axioms twice_pos
#print axioms denominator_pos
#print axioms radius_sum
#print axioms add_halves
#print axioms initial_budget
#print axioms response_bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicTwists
