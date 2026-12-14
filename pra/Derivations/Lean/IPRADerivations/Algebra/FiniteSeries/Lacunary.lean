import IPRADerivations.Algebra.FiniteSeries.Tail
import IPRADerivations.Algebra.FiniteSeries.PowerCutoff

/-! # Finite sums of powers with exponents p^(j+k*i) -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def lacunaryData (q F R S N A p k T : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N A) (pairT p (pairT k T)))
omit [Coefficients] in
ipra_subst lacunaryData

def lacunaryBody : PTm 2 :=
  let j := fstT (var 1)
  let d := sndT (var 1)
  let u := fstT (fstT d)
  let v := sndT (fstT d)
  let w := fstT (sndT d)
  let z := sndT (sndT d)
  jetPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w) (pw (fstT z) (j+fstT (sndT z)*var 0))

theorem lacunary_at (q F R S N A p k T j i : PTm n) :
    Γ ⊢[PRAAx] inst2 lacunaryBody i (pairT j (lacunaryData q F R S N A p k T)) ≐
      jetPower q F R S N A (pw p (j+k*i)) := by
  ipra_eval [lacunaryBody,lacunaryData,subst_jetPower,pw]

/-- Sum T terms starting at exponent p^j with ratio p^k between exponents. -/
def lacunary (q F R S N A p k T j : PTm n) :=
  jetSum lacunaryBody q F N T (pairT j (lacunaryData q F R S N A p k T))
omit [Coefficients] in
ipra_subst lacunary [subst_jetSum,subst_lacunaryData]

theorem lacunary_congr (q F R S N A p k T : PTm n) {j l : PTm n}
    (h : Γ ⊢[PRAAx] j ≐ l) :
    Γ ⊢[PRAAx] lacunary q F R S N A p k T j ≐ lacunary q F R S N A p k T l := by
  ipra_rw [h] using [subst_lacunary]

theorem lacunary_out (q F R S N A p k T a j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (hj : Γ ⊢[PRAAx] le T j) :
    Γ ⊢[PRAAx] lacunary q F R S N A p k T j ≐ jetZero q F N := by
  unfold lacunary
  refine Prf.eqTrans ?_ (jet_sum_zero lacunaryBody q F N (pairT j (lacunaryData q F R S N A p k T)))
  refine jet_sum_extend _ _ _ _ zero T _ (le_trans Common.one_le_two hq) (zero_le _) ?_
  ipra_enter [_hi,_hz] with [hq,hF,hR,hp,hA,endAt,hj] using [subst_lacunaryData,subst_jetVanish]
  refine (lacunary_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact jet_iterated_power_out _ _ _ _ _ _ _ _ _ _ hq hF hR hp hA endAt
    (le_trans hj (le_add_right _ _))

theorem lacunary_step (q F R S N A p k T a j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] lacunary q F R S N A p k T j ≐
      jetAdd q F N (jetPower q F R S N A (pw p j)) (lacunary q F R S N A p k T (j+k)) := by
  let d := lacunaryData q F R S N A p k T
  have last := (lacunary_at (Γ := Γ) q F R S N A p k T j T).eqTrans
    (jet_iterated_power_out _ _ _ _ _ _ _ _ _ _ hq hF hR hp hA endAt
      (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hk)) (le_add_left _ _)))
  have head := lacunary_at (Γ := Γ) q F R S N A p k T j zero
  ipra_rw [mul_zero,add_zero] at head using [subst_jetPower]
  refine Prf.eqTrans ?_ (jet_add_congr _ _ _ head (.eqRefl _))
  refine jet_sum_shift _ _ _ _ _ _ (pairT j d) (pairT (j+k) d) (le_trans Common.one_le_two hq) last ?_
  unfold d
  ipra_enter [_hi] using [subst_lacunaryData]
  refine (lacunary_at _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (lacunary_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  ipra_scope i sh Δ shifting [j,k]
  have e : Δ ⊢[PRAAx] j'+k'*succ i ≐ j'+k'+k'*i := by ipra_ring
  ipra_rw [e] using [subst_jetPower]

#print axioms lacunary_step
#print axioms lacunary_at
#print axioms lacunary_congr
#print axioms lacunary_out

end LeanProofs.IPRA.Algebra.FiniteSeries
