import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBundleCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramSquares
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRealTrace

/-! The signed coordinates read the Frobenius norm of the full
Gram table at the fourth power of the common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateBundle

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalMetric (qnormSq qnormSq_represents subst_qnormSq)
open RationalArithmetic (represents)
open SpreadGramEntries (Coordinates channel)
open SpreadGramDiagonal (magnitude)
open SpreadGramExchange (mass)
open SpreadGramCovariance (normBody data subst_data)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadTranslatedTable (index panel subst_panel panel_at numerator_at)
open SpreadTranslatedMoment (fourth subst_fourth)
open SpreadGramSquares (real_at atIndex squares)
open SpreadRealTrace (reads change_read accumulate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point (X : Coordinates) (T : PTm 3) (G L d x y R g i h j : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (e : Γ ⊢[PRAAx] panel X T G L d x y R)
    (hg : Γ ⊢[PRAAx] lt g G) (hi : Γ ⊢[PRAAx] lt i d)
    (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] represents (qnormSq (cell (gram (bundle T G L d y) L (G*d)) (g*d+i) (h*d+j)))
      (ZT.ofNat (inst2 (normBody X) (index G d g i h j) (data G d L x))) (fourth R) := by
  have h := SpreadTranslatedTable.gram_at X _ _ L G d g h x R i j
    (panel_at _ _ _ _ _ _ _ _ _ e hg) (panel_at _ _ _ _ _ _ _ _ _ e hh) hR hi hj hh
  refine scalar_congr ?_ ?_ (.eqRefl _) (qnormSq_represents _ _ _ (Common.one_le_mul _ _ hR hR) h)
  · ipra_rw [gram_at T G L d y _ _ _ _ hg hi hh hj] using [subst_qnormSq]
  · exact ZT.derive (by rw [ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (numerator_at _ _ _)])

theorem indexed (X : Coordinates) (T : PTm 3) (G L d x y R t : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (e : Γ ⊢[PRAAx] panel X T G L d x y R)
    (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one (G*d))
    (ht : Γ ⊢[PRAAx] lt t ((G*d)*(G*d))) :
    Γ ⊢[PRAAx] reads (inst2 SpreadGramSquares.body t (pairT (G*d) (gram (bundle T G L d y) L (G*d))))
      ((ZB.ofNat (normBody X)).val t (data G d L x)) (fourth R) := by
  have hD := Common.pos_of_one_le hd
  have hN := Common.pos_of_one_le hn
  have u := div_mod_at (x := t) hN
  have a := div_mod_at (x := quo t (G*d)) hD
  have b := div_mod_at (x := rem t (G*d)) hD
  have hg := Division.quo_lt_of_lt_mul hD (lt_congr (.eqRefl _) (mul_comm _ _)
    (Division.quo_lt_of_lt_mul hN ht))
  have hh := Division.quo_lt_of_lt_mul hD (lt_congr (.eqRefl _) (mul_comm _ _) u.andE₂)
  have p := a.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have q := b.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have pos := u.andE₁.eqTrans (congrAdd ((mul_comm _ _).eqTrans (congrMul p (.eqRefl _))) q)
  refine scalar_congr ?_ ?_ (.eqRefl _) (point X T _ _ _ _ _ _ _ _ _ _ hR e hg a.andE₂ hh b.andE₂)
  · refine Prf.eqTrans ?_ (real_at _ _ _).eqSymm
    unfold atIndex
    ipra_rw [p.eqSymm,q.eqSymm] using [subst_qnormSq,subst_cell]
  · apply ZT.derive
    rw [ZT.toZ_ofNat,ZB.toZ_val]
    simp only [ZB.ofNat,show inst2 (zero : PTm 2) t (data G d L x) = zero by simp [inst2],
      Q.mk_zero,map_zero,sub_zero]
    exact natEq (congrInst2 (normBody X) pos.eqSymm (.eqRefl _))

theorem value (X : Coordinates) (T : PTm 3) (G L d x y R : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (e : Γ ⊢[PRAAx] panel X T G L d x y R)
    (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one (G*d)) :
    Γ ⊢[PRAAx] reads (total T G L d y) (ZT.ofNat (mass X true (G*d) L x)) (fourth R) := by
  have h2 := Common.one_le_mul _ _ hR hR
  refine change_read (squares (bundle T G L d y) L _ hn) ?_
    (accumulate SpreadGramSquares.body (ZB.ofNat (normBody X)) _ _ (data G d L x) _ (Common.one_le_mul _ _ h2 h2) ?_)
  · have add := sum_add (Γ := Γ)
      (magnitude (channel X true false)*magnitude (channel X true false))
      (magnitude (channel X true true)*magnitude (channel X true true))
      ((G*d)*(G*d)) (data G d L x)
    rw [ZB.toZ_sum_ofNat,ZT.toZ_ofNat]
    exact natEq add
  · ipra_enter [ht] with [hR,e,hd,hn] using [subst_data,subst_bundle,subst_gram,subst_panel]
    exact indexed X T _ _ _ _ _ _ _ hR e hd hn ht

#print axioms value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateBundle
