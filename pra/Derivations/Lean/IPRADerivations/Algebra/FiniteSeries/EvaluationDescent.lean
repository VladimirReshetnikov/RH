import IPRADerivations.Algebra.FiniteSeries.CoordinateQuotient
import IPRADerivations.Algebra.FiniteSeries.EvaluationInjective
import IPRADerivations.Algebra.FiniteSeries.EvaluationArgument
import IPRADerivations.Algebra.FiniteSeries.EvaluationOpposite
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic
import IPRADerivations.Algebra.FiniteSeries.RescaleDescent

/-! # From an identity after evaluation at a `p`-divisible coordinate to one modulo `p`

Let `Y` be a normalized series with no constant term, every row divisible
by `p` and linear row `s = p·1`, at precision `q = p^k`. Dividing by `p`
coordinatewise gives `Y₁` with `s·Y₁ = Y` (`jet_coord_quotient_act`), so
`H(Y) = H(sT)(Y₁)` (`eval_jet_rescale`). The linear row `z` of `Y₁`
satisfies `s·z = s`, so `z^m` fixes row `m` of every rescaling by `s`;
this replaces an inverse of `z` in the injectivity argument
(`eval_rescale_vanish`). If `A(Y) = B(Y)` then the rescalings of `A` and
`B` agree through degree `d`, row `m` gives `p^m·A_m = p^m·B_m`, and for
`m ≤ d < k` the rows agree modulo `p` (`scale_power_cancel`). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)
open HeckeColengthResidueSums (scalarVector)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- If `s·z = s`, then `z^m` fixes row `m` of a rescaling by `s`. -/
theorem rescale_row_fixed (q F R S N s z D m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffMul q F R S s z ≐ s) (hm : Γ ⊢[PRAAx] lt m N) :
    let Δ := jetRescale q F R S N s D
    Γ ⊢[PRAAx] coeffMul q F R S (entry Δ m) (coeffPower q F R S z m) ≐ entry Δ m := by
  intro Δ
  have pos := le_trans Common.one_le_two hq
  have Pz : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S s m) (coeffPower q F R S z m) ≐
      coeffPower q F R S s m :=
    (coeff_power_product q F R S s z m hq hF hR).eqSymm.eqTrans (coeff_power_congr _ _ _ _ hz (.eqRefl _))
  have row := jet_rescale_at q F R S N s D m hm
  refine (mul_pair_congr _ _ _ _ row (.eqRefl _)).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ pos hF) (.eqRefl _)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) Pz).eqTrans ?_
  exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans row.eqSymm

/-- One row of a rescaling that vanishes after evaluation. -/
theorem rescale_entry_zero (q F R S d N Z s D m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z one) (hdN : Γ ⊢[PRAAx] lt d N)
    (hz : Γ ⊢[PRAAx] coeffMul q F R S s (entry Z one) ≐ s)
    (h0 : Γ ⊢[PRAAx] evalJet q F R S d N Z (jetRescale q F R S (succ d) s D) ≐ jetZero q F N)
    (hv : Γ ⊢[PRAAx] jetVanish q F (succ d) (jetRescale q F R S (succ d) s D) m)
    (hmd : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry (jetRescale q F R S (succ d) s D) m ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  have hmN := lt_of_le_of_lt hmd hdN
  let Δ := jetRescale q F R S (succ d) s D
  have lead := eval_jet_leading_power q F R S d N Z Δ m pos low hv hmd hmN
  have fixed := rescale_row_fixed q F R S (succ d) s (entry Z one) D m hq hF hR hz
    (Common.lt_succ_of_le hmd)
  exact fixed.eqSymm.eqTrans (lead.eqSymm.eqTrans
    ((entry_congr h0 (.eqRefl _)).eqTrans (jet_zero_at _ _ _ _ hmN)))

/-- Evaluation at `Z` detects a rescaling by `s` when the linear row `z` of `Z` fixes `s`. -/
theorem eval_rescale_vanish (q F R S d N Z s D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z one) (hdN : Γ ⊢[PRAAx] lt d N)
    (hz : Γ ⊢[PRAAx] coeffMul q F R S s (entry Z one) ≐ s)
    (h0 : Γ ⊢[PRAAx] evalJet q F R S d N Z (jetRescale q F R S (succ d) s D) ≐ jetZero q F N) :
    Γ ⊢[PRAAx] sameThrough (jetRescale q F R S (succ d) s D) (jetZero q F (succ d)) d := by
  have v0 : Γ ⊢[PRAAx] jetVanish q F (succ d) (jetRescale q F R S (succ d) s D) zero := by
    unfold jetVanish
    ipra_enter [_hi,h0'] using [subst_entry,subst_coeffZero]
    exact lt_zero_absurd _ h0'
  refine same_through_induct _ _ _ ?_ ?_
  · exact (rescale_entry_zero q F R S d N Z s D zero hq hF hR low hdN hz h0 v0 (zero_le d)).eqTrans
      (jet_zero_at _ _ _ _ (Common.lt_succ_of_le (zero_le d))).eqSymm
  · ipra_enter [hi,hs] with [hq,hF,hR,low,hdN,hz,h0] using [subst_sameThrough,subst_jetZero,
      subst_entry,subst_jetVanish,subst_evalJet,subst_coeffMul,subst_jetRescale,pw,
      ConciseIPRA.PTm.subst_succ]
    have hv := vanish_of_same_through _ _ _ _ _ hs
    have hsd : _ ⊢[PRAAx] le (succ (var 0)) (Syn.shift d) := hi
    exact (rescale_entry_zero _ _ _ _ _ _ _ _ _ _ hq hF hR low hdN hz h0 hv hsd).eqTrans
      (jet_zero_at _ _ _ _ (Common.lt_succ_of_le hsd)).eqSymm

variable [ModularCoefficients]

/-- `X + (q−1)·X = 0` rowwise for a normalized series. -/
theorem jet_add_inverse (q F N X : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (norm : Γ ⊢[PRAAx] jetScale q F N one X ≐ X) :
    Γ ⊢[PRAAx] jetAdd q F N X (jetScale q F N (pred q) X) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,norm] using [subst_jetAdd,subst_jetScale,subst_jetZero,subst_entry]
  ipra_scope i sh Δ shifting [q,F,N,X]
  have oneX := (jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr norm (.eqRefl i))
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) (jet_scale_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (coeff_add_inverse _ _ _ hq oneX).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm

/-- Cancel an opposite: `X + (q−1)·Y = 0` with `X`, `Y` normalized gives `X = Y`. -/
theorem coeff_eq_of_sub_zero (q F X Y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X) (hY : Γ ⊢[PRAAx] coeffScale q F one Y ≐ Y)
    (h : Γ ⊢[PRAAx] coeffAdd q F X (coeffScale q F (pred q) Y) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have neg : Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F (pred q) Y) ≐ coeffScale q F (pred q) Y := by
    refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  have opp := coeff_opposite_of_sum _ _ _ _ hq hX neg h
  have twice := coeff_opposite_of_sum _ _ _ _ hq hY neg (coeff_add_inverse _ _ _ hq hY)
  exact opp.eqTrans twice.eqSymm

variable [CoordinateCoefficients]

/-- The descent: an identity after evaluation at a normalized `p`-divisible coordinate with
linear row `p·1` holds modulo `p` in every row below the precision exponent. -/
theorem eval_descent (p k F R S d Y A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (succ d) Y one)
    (tan : Γ ⊢[PRAAx] entry Y one ≐ coeffScalar (pw p k) F R S p)
    (div : Γ ⊢[PRAAx] jetDivisible (pw p k) F p (succ d) Y)
    (fix : Γ ⊢[PRAAx] jetAct (pw p k) F R S (succ d) (coeffUnit (pw p k) F R S) Y ≐ Y)
    (eq : Γ ⊢[PRAAx] evalJet (pw p k) F R S d (succ d) Y A ≐ evalJet (pw p k) F R S d (succ d) Y B)
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let u := coeffUnit q F R S
    Γ ⊢[PRAAx] scalarVector p F one (coeffMul q F R S u (entry A m)) ≐
      scalarVector p F one (coeffMul q F R S u (entry B m)) := by
  intro q u
  have h₂ : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hp1 := le_trans Common.one_le_two h₂
  have hk : Γ ⊢[PRAAx] lt zero k := lt_of_le_of_lt (zero_le d) hdk
  have hq : Γ ⊢[PRAAx] le two q :=
    le_congr (.eqRefl _) (.eqRefl _) (lt_congr (pw_zero p) (.eqRefl _) (pw_lt_exp h₂ hk))
  have pos := le_trans Common.one_le_two hq
  let M := pw p (pred k)
  have hM : Γ ⊢[PRAAx] le one M := pw_one_le hp1 (pred k)
  have factor : Γ ⊢[PRAAx] q ≐ p * M :=
    (congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl p)).eqTrans ((pw_succ p (pred k)).eqTrans (mul_comm _ _))
  let s := coeffScalar q F R S p
  let Y₁ := jetCoordQuotient p F (succ d) Y
  let D := jetAdd q F (succ d) A (jetScale q F (succ d) (pred q) B)
  have act := jet_coord_quotient_act p M q F R S (succ d) Y hp1 hM factor hF div fix
  have evD : Γ ⊢[PRAAx] evalJet q F R S d (succ d) Y D ≐ jetZero q F (succ d) :=
    (eval_jet_add q F R S d (succ d) Y A _ pos).eqTrans
      ((jet_add_congr _ _ _ eq (eval_jet_scale q F R S d (succ d) Y (pred q) B pos)).eqTrans
        (jet_add_inverse q F (succ d) _ pos (eval_jet_scale_one q F R S d (succ d) Y B pos)))
  have ev1 : Γ ⊢[PRAAx] evalJet q F R S d (succ d) Y₁ (jetRescale q F R S (succ d) s D) ≐
      jetZero q F (succ d) :=
    (eval_jet_rescale q F R S d (succ d) s Y₁ D hq hF hR).eqTrans
      ((eval_jet_congr _ _ _ _ _ _ act (.eqRefl _)).eqTrans evD)
  have low1 := jet_coord_quotient_low p q F (succ d) Y low
  have tan1 := jet_coord_quotient_tangent p M q F R S (succ d) Y hp1 hM factor hq hF hR
    (Common.succ_le_succ hd) tan
  have vanish := eval_rescale_vanish q F R S d (succ d) Y₁ s D hq hF hR low1
    (Common.lt_succ_of_le (le_refl d)) tan1 ev1
  have hmS : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hm
  have zero_m := (same_through_at vanish hm).eqTrans (jet_zero_at _ _ _ _ hmS)
  let P := coeffPower q F R S s m
  have rowD : Γ ⊢[PRAAx] entry (jetRescale q F R S (succ d) s D) m ≐
      coeffAdd q F (coeffMul q F R S P (entry A m))
        (coeffScale q F (pred q) (coeffMul q F R S P (entry B m))) :=
    (jet_rescale_at _ _ _ _ _ _ _ _ hmS).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) ((jet_add_at _ _ _ _ _ _ hmS).eqTrans
        (sum_congr _ _ (.eqRefl _) (jet_scale_at _ _ _ _ _ _ hmS)))).eqTrans
        ((mul_add_vec _ _ _ _ _ _ _ pos).eqTrans
          (sum_congr _ _ (.eqRefl _) (coeff_scalar_right _ _ _ _ _ _ _ pos hF))))
  have same : Γ ⊢[PRAAx] coeffMul q F R S P (entry A m) ≐ coeffMul q F R S P (entry B m) :=
    coeff_eq_of_sub_zero q F _ _ pos (one_product _ _ _ _ _ _ pos) (one_product _ _ _ _ _ _ pos)
      (rowD.eqSymm.eqTrans zero_m)
  have row : ∀ C : PTm n, Γ ⊢[PRAAx] coeffMul q F R S P C ≐
      coeffScale q F (pw p m) (coeffMul q F R S u C) := fun C =>
    (mul_pair_congr _ _ _ _ (coeff_scalar_power _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
      (coeff_scalar_left _ _ _ _ _ _ _ pos)
  exact scale_power_cancel p k F m _ _ hp (lt_of_le_of_lt hm hdk)
    ((row _).eqSymm.eqTrans (same.eqTrans (row _)))

#print axioms rescale_row_fixed
#print axioms eval_rescale_vanish
#print axioms jet_add_inverse
#print axioms coeff_eq_of_sub_zero
#print axioms eval_descent

end LeanProofs.IPRA.Algebra.FiniteSeries
