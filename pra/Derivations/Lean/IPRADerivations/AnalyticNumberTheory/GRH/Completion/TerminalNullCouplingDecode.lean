import IPRADerivations.Combinatorics.AxisIndex

/-! Decode a flattened site, row and coefficient label. An in-range index already forces both divisors to be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Combinatorics

variable {n : ℕ} {Γ : List (Fm PTm n)}

def indexSite (b W u : PTm n) := quo (quo u W) b
def indexRow (b W u : PTm n) := rem (quo u W) b
def indexLabel (W u : PTm n) := rem u W

ipra_subst indexSite [quo,subst_ap2]
ipra_subst indexRow [quo,rem,subst_ap2]
ipra_subst indexLabel [rem,subst_ap2]

-- The coupling catalogue opens this private lemma by module name.
private theorem split_pair (N W u : PTm n) (h : Γ ⊢[PRAAx] lt u (N*W)) :
    Γ ⊢[PRAAx] lt (quo u W) N ⋏ lt (rem u W) W ⋏ quo u W*W + rem u W ≐ u :=
  AxisIndex.split_pair N W u h

theorem address_split (Q b W u : PTm n) (h : Γ ⊢[PRAAx] lt u ((Q*b)*W)) :
    Γ ⊢[PRAAx] lt (indexSite b W u) Q ⋏ lt (indexRow b W u) b ⋏ lt (indexLabel W u) W ⋏
      (indexSite b W u*b + indexRow b W u)*W + indexLabel W u ≐ u :=
  AxisIndex.split Q b W u h

theorem address_at (b W s r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j W) :
    let u := (s*b+r)*W+j
    Γ ⊢[PRAAx] indexSite b W u ≐ s ⋏ indexRow b W u ≐ r ⋏ indexLabel W u ≐ j :=
  AxisIndex.read b W s r j hr hj

#print axioms split_pair
#print axioms address_split
#print axioms address_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
