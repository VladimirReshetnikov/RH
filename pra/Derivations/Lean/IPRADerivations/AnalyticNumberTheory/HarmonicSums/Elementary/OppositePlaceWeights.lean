import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.PrimeRemainderPlaceWeights
import IPRADerivations.Foundations.NaturalMinimum

/-! # Two clipped contributions from opposite sites

If either the first singleton count or the second vanishes and
the opposite weight is off, the two column allowances are bounded
by `b + offWeight + 2B`. This saves `b − offWeight` compared with
bounding both weights independently. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights

open_ipra
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet_le_left meet_le_right)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem off_le {x N : PTm n} (b : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (hn : Γ ⊢[PRAAx] le x N) : Γ ⊢[PRAAx] le (offWeight x N b) b := by
  have pos := le_trans hx hn
  exact Common.mul_cancel_le pos
    (le_trans (Division.mul_quo_le (Common.pos_of_one_le pos)) (mul_le_mul_right b hn))

theorem weight_le {x N b : PTm n} (u : PTm n) (small : Γ ⊢[PRAAx] le (offWeight x N b) b) :
    Γ ⊢[PRAAx] le (placeWeight u x N b) b := by
  unfold placeWeight
  ipra_le 𝔞 (monus one (eqb u one))*sl small with 𝔞 b*natEq (Common.eqb_compl_add (Γ := Γ) u one)

def zeroAllowance (x N b m B H : PTm n) :=
  b+B+(offWeight x N b+B)+(m*offWeight x N b+H)

ipra_subst zeroAllowance {v} [subst_offWeight]

theorem allowance_le (x N b m B H : PTm n) (small : Γ ⊢[PRAAx] le (offWeight x N b) b) :
    Γ ⊢[PRAAx] le (zeroAllowance x N b m B H) (two*(b+B)+m*offWeight x N b+H) := by
  ipra_le [zeroAllowance] sl small

/-- `L,R` count surviving singletons, `C,D` count columns and
`S,T` count boxes. Upper bounds on all six counts suffice. -/
theorem opposite_minima (L R C D S T f g u v x N b m B H : PTm n)
    (small : Γ ⊢[PRAAx] le (offWeight x N b) b)
    (sep : Γ ⊢[PRAAx] ((f ≐ zero) ⋏ v ≐ zero) ⋎ ((g ≐ zero) ⋏ u ≐ zero))
    (left : Γ ⊢[PRAAx] le L (f*(x*b))) (right : Γ ⊢[PRAAx] le R (g*(x*b)))
    (cols : Γ ⊢[PRAAx] le C (placeWeight u x N b+B))
    (cols' : Γ ⊢[PRAAx] le D (placeWeight v x N b+B))
    (boxes : Γ ⊢[PRAAx] le S (m*placeWeight u x N b+H))
    (boxes' : Γ ⊢[PRAAx] le T (m*placeWeight v x N b+H)) :
    Γ ⊢[PRAAx] le (minimum L (one*(D+R))+C+minimum S (one*T)) (zeroAllowance x N b m B H) := by
  ipra_rcases sep as ⟨nilL,off⟩ | ⟨nilR,off⟩ with [small,left,right,cols,cols',boxes,boxes']
  · have l := le_congr (.eqRefl _) (mul_eq_zero_of_left nilL) left
    ipra_le [minimum,zeroAllowance] sl (meet_le_left L (one*(D+R))) + sl l +
      sl cols + sl (weight_le u small) + 𝔞 (offWeight x N b+B) +
      sl (meet_le_right S (one*T)) + sl boxes' with 𝔞 m*natEq (weight_unselected _ x N b off)
  · have r := le_congr (.eqRefl _) (mul_eq_zero_of_left nilR) right
    ipra_le [minimum,zeroAllowance] sl (meet_le_right L (one*(D+R))) + sl r +
      sl cols' + sl (weight_le v small) + sl cols + sl (meet_le_left S (one*T)) +
      sl boxes with 𝔞 (one+m)*natEq (weight_unselected _ x N b off)

#print axioms opposite_minima
#print axioms allowance_le

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights
