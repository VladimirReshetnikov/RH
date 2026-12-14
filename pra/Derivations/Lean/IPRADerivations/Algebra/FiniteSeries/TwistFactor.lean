import IPRADerivations.Algebra.FiniteSeries.TwistRoot

/-! # Factor a corrected power through a residual norm

Collect the orbit of Y first. An arbitrary correction H then contributes
its ordinary m-th power to the remaining factor. The twist need not
fix H, and the orbit may be open. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.Iteration (orbit orbit_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_factor_product (q F R S d L z s p Y W m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hY : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Y)
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) W)
    (fixedY : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) Y (jetUnit q F R S (wordLength d L)) ≐ Y)
    (step : Γ ⊢[PRAAx] Y ≐ jetMul q F R S (wordLength d L)
      (wordTwist q F R S d L z s Y) (wordDilation q F d L p W)) :
    let N := wordLength d L
    let y := pairT (jetUnit q F R S N) (pairT (tripleData q F R S d L z s) W)
    let B := jetProduct (orbit twistStep) q F R S N m y
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N B ⋏
      (jetPower q F R S N Y m ≐ jetMul q F R S N
        (twistNorm q F R S d L z s Y m) (wordDilation q F d L p B)) := by
  intro N y B
  refine word_factor_product (orbit twistBody) (orbit twistStep) q F R S d L p m Y
    (pairT Y (tripleData q F R S d L z s)) y hq hF hR ?_
  unfold y N
  ipra_enter [_hi] with [hq,hF,hR,hY,hW,fixedY,step] using [subst_jetSupport,subst_wordLength,
    subst_jetMul,subst_jetUnit,subst_wordTwist,subst_wordDilation,subst_tripleData,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,d,L,z,s,p,Y,W]
  have row := (twist_iterate q' F' R' S' d' L' z' s' p' Y' W' i hq hF hR hY hW fixedY step).andE₂
  refine .andI ?_ (row.andE₂.eqTrans ?_)
  · ipra_rw [orbit_at] using [subst_jetSupport]
    exact row.andE₁
  exact jet_mul_congr _ _ _ _ _ (orbit_at _ _ _ _).eqSymm
    (word_dilation_congr _ _ _ _ _ (orbit_at _ _ _ _).eqSymm)

theorem twist_factor_power (q F R S d L z s p Y H W m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hY : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Y)
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) W)
    (fixedY : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) Y (jetUnit q F R S (wordLength d L)) ≐ Y)
    (step : Γ ⊢[PRAAx] Y ≐ jetMul q F R S (wordLength d L)
      (wordTwist q F R S d L z s Y) (wordDilation q F d L p W)) :
    let N := wordLength d L
    let B := twistProduct q F R S d L z s W m
    let P := jetMul q F R S N Y H
    let Q := jetMul q F R S N (twistNorm q F R S d L z s Y m) (jetPower q F R S N H m)
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N B ⋏
      (jetPower q F R S N P m ≐ jetMul q F R S N Q (wordDilation q F d L p B)) := by
  have facts := twist_factor_product q F R S d L z s p Y W m hq hF hR hY hW fixedY step
  have unit := jet_support_const wordMask (pairT d L) q F (wordLength d L)
    (coeffUnit q F R S) (Γ := Γ) (word_mask_zero _ _)
  have pos := le_trans Common.one_le_two hq
  refine .andI (jet_support_mul _ _ _ _ R S _ _ _ (word_support_closed _ _) unit facts.andE₁) ?_
  refine (jet_power_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ facts.andE₂
    ((jet_power_unit _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (jet_mul_comm _ _ _ _ _ _ _ pos hF))).eqTrans ?_
  refine (jet_mul_interchange _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_)
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (word_dilation_unit _ _ _ _ _ _ _ hq hF hR).eqSymm (.eqRefl _)).eqTrans
    (word_dilation_mul _ _ _ _ _ _ _ _ _ pos hF unit facts.andE₁).eqSymm

#print axioms twist_factor_product
#print axioms twist_factor_power

end LeanProofs.IPRA.Algebra.FiniteSeries
