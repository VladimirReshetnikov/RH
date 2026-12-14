import IPRADerivations.Algebra.FiniteSeries.Lacunary
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! # The row of all positive gaps from a given index -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A pair with lower index j and gap e gives (A^(p^e) A)^(p^j). -/
def gapPower (q F R S N A p e j : PTm n) :=
  let P := jetPower q F R S N
  P (jetMul q F R S N (P A (pw p e)) A) (pw p j)
omit [Coefficients] in
ipra_subst gapPower [subst_jetPower,subst_jetMul]

def gapBody : PTm 2 :=
  let j := fstT (var 1)
  let d := sndT (var 1)
  let u := fstT (fstT d)
  let v := sndT (fstT d)
  let w := fstT (sndT d)
  let z := sndT (sndT d)
  gapPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w) (fstT z) (succ (fstT (sndT z)*var 0)) j

theorem gap_at (q F R S N A p k T j i : PTm n) :
    Γ ⊢[PRAAx] inst2 gapBody i (pairT j (lacunaryData q F R S N A p k T)) ≐
      gapPower q F R S N A p (succ (k*i)) j := by
  ipra_eval [gapBody,lacunaryData,subst_gapPower]

/-- The gaps are 1, 1+k, 1+2k, ... . -/
def gapRow (q F R S N A p k T j : PTm n) :=
  jetSum gapBody q F N T (pairT j (lacunaryData q F R S N A p k T))
omit [Coefficients] in
ipra_subst gapRow [subst_jetSum,subst_lacunaryData]

theorem gap_row (q F R S N A p k T j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetPower q F R S N A (pw p j))
      (lacunary q F R S N A p k T (succ j)) ≐ gapRow q F R S N A p k T j := by
  unfold lacunary gapRow
  refine jet_sum_product _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR] using [subst_jetPower,subst_lacunaryData]
  ipra_scope i sh Δ shifting [j,k]
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (lacunary_at _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (gap_at _ _ _ _ _ _ _ _ _ _ _).eqSymm
  have e : Δ ⊢[PRAAx] succ j' + k'*i ≐ j' + succ (k'*i) := by ipra_ring
  ipra_rw [e] using [subst_jetPower,subst_jetMul]
  exact jet_power_gap _ _ _ _ _ _ _ _ _ hq hF hR

#print axioms gap_at
#print axioms gap_row

end LeanProofs.IPRA.Algebra.FiniteSeries
