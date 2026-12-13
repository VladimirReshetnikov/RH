import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousParts

/-! Separate the true degree from the Kronecker address. The extra stride prevents carries from a different homogeneous component. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

def stride (d U : PTm n) := succ (d*U)
ipra_subst stride

def address (d U k e : PTm n) := e + k * stride d U
ipra_subst address

theorem block_lt (d U k m e f : PTm n) (he : Γ ⊢[PRAAx] lt e (stride d U))
    (hkm : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] lt (address d U k e) (address d U m f) := by
  have h := mul_le_mul_right (stride d U) hkm
  unfold address
  refine le_trans ?_ (le_trans h (le_add_left _ f))
  exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (k * stride d U) he)

theorem separated (d U k e i : PTm n) (he : Γ ⊢[PRAAx] le e (k*U))
    (hi : Γ ⊢[PRAAx] lt i (stride d U))
    (eq : Γ ⊢[PRAAx] address d U k e ≐ address d U d i) :
    Γ ⊢[PRAAx] k ≐ d ⋏ e ≐ i := by
  ipra_cases (lt_or_le k d) as [low,after] with [he,hi,eq]
  · have small : _ ⊢[PRAAx] lt e (stride d U) :=
      Common.succ_le_succ (le_trans he (mul_le_mul_right _ (le_of_lt low)))
    have early := block_lt _ _ _ _ _ i small low
    exact .botE _ (lt_irrefl _ _ (lt_congr eq (.eqRefl _) early))
  ipra_cases (lt_or_le d k) as [high,before] with [after,eq,hi]
  · have late := block_lt _ _ _ _ _ e hi high
    exact .botE _ (lt_irrefl _ _ (lt_congr eq.eqSymm (.eqRefl _) late))
  have deg := le_antisymm before after
  have same := (congrAdd (.eqRefl e) (congrMul deg.eqSymm (.eqRefl (stride d U)))).eqTrans eq
  exact .andI deg (le_antisymm (le_of_add_le_add_right (le_congr (.eqRefl _) same (le_refl _)))
    (le_of_add_le_add_right (le_congr same (.eqRefl _) (le_refl _))))

#print axioms block_lt
#print axioms separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
