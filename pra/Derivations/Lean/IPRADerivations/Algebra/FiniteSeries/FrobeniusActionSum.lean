import IPRADerivations.Algebra.FiniteSeries.FrobeniusSumIterate
import IPRADerivations.Algebra.FiniteSeries.SumLinear

/-! Applying a fixed coefficient to the iterated Frobenius of a finite sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def frobeniusBody (f : PTm 2) : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := fstT (sndT (var 1))
  jetPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT w)
    (inst2 f (var 0) (sndT (sndT (var 1)))) (pw (fstT u) (sndT w))

private theorem frobenius_at (f : PTm 2) (p F R S N j x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (frobeniusBody f) i (crossData p F R S N j x) ≐
      jetPower p F R S N (inst2 f i x) (pw p j) := by
  ipra_eval [frobeniusBody,crossData,subst_jetPower,subst_inst2,pw]
  have data := snd_pair (Γ := Γ) (pairT (pairT p F) (pairT R S)) (pairT (pairT N j) x)
  exact jet_power_congr _ _ _ _ _ (congrInst2 f (.eqRefl i) data.sndE) (.eqRefl _)

theorem jet_act_frobenius_sum [ModularCoefficients] (f g : PTm 2) (p F R S N C t x y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetAct (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift C)
        (jetPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (inst2 f (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift j))) ≐
            inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetAct p F R S N C (jetPower p F R S N (jetSum f p F N t x) (pw p j)) ≐
      jetSum g p F N t y := by
  refine (jet_act_congr _ _ _ _ _ (.eqRefl C)
    (jet_frobenius_sum_iterate f (frobeniusBody f) p F R S N t x (crossData p F R S N j x)
      j hp hF hR ?_)).eqTrans ?_
  · ipra_enter [_hi] using [subst_crossData]
    exact (frobenius_at _ _ _ _ _ _ _ _ _).eqSymm
  · refine jet_sum_act _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) ?_
    ipra_enter [hi] using [subst_crossData]
    exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (frobenius_at _ _ _ _ _ _ _ _ _)).eqTrans
      (rows.allOpen.wk.impE hi)

#print axioms jet_act_frobenius_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
