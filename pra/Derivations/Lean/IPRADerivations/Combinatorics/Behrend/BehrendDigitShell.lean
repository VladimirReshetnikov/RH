import IPRADerivations.Foundations.FiniteLargestFiber
import IPRADerivations.Combinatorics.Behrend.WeightedDigitSphere
import IPRADerivations.Foundations.MixedRadixExpansion
import IPRADerivations.Core.Division

/-! Group the vectors in a digit box by squared length. Select a
large group by bounded search and embed it injectively in a larger radix. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Combinatorics.BehrendDigitShell

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_digit weighted_digit_body_at)
open LeanProofs.IPRA.Foundations.MixedRadix (Cd Pl inst2_dP)
open LeanProofs.IPRA.Foundations.MixedRadixExpansion (dgB inst2_dgB reencode)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count selectedClass selected_class_count)
open WeightedDigitSphere (digitsBelow squaredLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def boxRadix : PTm 2 := sndT (var 1)

/-- Decode one digit of the base-\(H\) box index. The fixed
parameter is the pair of the code and its base. -/
def boxDigit : PTm 2 := dgB boxRadix

private theorem radix_at (e H i : PTm n) :
    Γ ⊢[PRAAx] inst2 boxRadix i (pairT e H) ≐ H := by
  simpa only [boxRadix,inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using (snd_pair (Γ := Γ) e H)

private theorem box_product (e H N : PTm n) :
    Γ ⊢[PRAAx] Pl boxRadix N (pairT e H) ≐ pw H N := by
  refine prod_const_of boxRadix N H (pairT e H) (.allI (.impI ?_))
  rw [shift_pairT]
  exact radix_at _ _ _

theorem box_digit_at (e H i : PTm n) :
    Γ ⊢[PRAAx] inst2 boxDigit i (pairT e H) ≐ rem (quo e (pw H i)) H := by
  rw [boxDigit,inst2_dgB]
  exact congrAp2 remF (congrAp2 quoF (fst_pair e H) (box_product e H i)) (radix_at e H i)

theorem box_digits_below (N e H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] digitsBelow boxDigit N (pairT e H) H := by
  unfold digitsBelow
  refine .allI (.impI ?_)
  rw [shift_pairT]
  let Δ := lt (var 0 : PTm (n+1)) (Syn.shift N) :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] Syn.shift H ≐ succ (pred (Syn.shift H)) :=
    Common.pos_of_one_le (Order.shift_one_le hH).wk
  exact lt_congr (box_digit_at _ _ _).eqSymm (.eqRefl _) (LeanProofs.IPRA.div_mod_at h).andE₂

/-- The norm class on a box index, with width and radix packed in the
parameter. -/
def boxClass : PTm 2 := squaredLength boxDigit (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem box_class_at (e N H : PTm n) :
    Γ ⊢[PRAAx] inst2 boxClass e (pairT N H) ≐ squaredLength boxDigit N (pairT e H) := by
  simp only [boxClass,squaredLength,inst2,subst_ap2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp2 (sumF _) (fst_pair N H) (congrPairT (.eqRefl _) (snd_pair N H))

private theorem box_squared_length_lt (N e H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] lt (squaredLength boxDigit N (pairT e H)) (N*(H*H)) := by
  let P := pred H
  have hP : Γ ⊢[PRAAx] lt P H :=
    le_congr (.eqRefl _) (Common.pos_of_one_le hH).eqSymm (le_refl _)
  have small := box_digits_below N e H hH
  have squares : Γ ⊢[PRAAx] le (squaredLength boxDigit N (pairT e H)) (N*(P*P)) := by
    apply sum_le_uniform_bound (boxDigit*boxDigit)
    ipra_enter [hi] with [hH] using [P,shift_pairT,PTm.subst_mul,PTm.subst_pred]
    let Δ := lt (var 0 : PTm (n+1)) (Syn.shift N) :: Γ.map Fm.shift
    have bare : Δ ⊢[PRAAx] lt (inst2 boxDigit (var 0) (pairT (Syn.shift e) (Syn.shift H))) (Syn.shift H) := by
      simpa only [Δ,Syn.shift,subst_pairT] using (small.allOpen.wk.impE hi)
    have oneDigit := Common.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le hH) bare)
    simp only [inst2,PTm.subst_mul]
    exact Common.mul_le_mul oneDigit oneDigit
  exact lt_of_le_of_lt squares (Order.mul_lt_mul_left hN (Common.sq_lt_sq hP))

/-- This radius is chosen by a literal bounded search over the possible
squared lengths. -/
def shellRadius (N H : PTm n) : PTm n := selectedClass boxClass (pw H N) (N*(H*H)) (pairT N H)

/-- The exact cardinal count of the chosen shell in its box. -/
def shellCount (N H : PTm n) : PTm n := count boxClass (pw H N) (pairT N H) (shellRadius N H)

theorem shell_cardinality (N H : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] lt (shellRadius N H) (N*(H*H)) ⋏
      le (pw H N) ((N*(H*H))*shellCount N H) := by
  apply selected_class_count boxClass (pw H N) (N*(H*H)) (pairT N H)
    (pw_one_le hH N) (Common.one_le_mul _ _ hN (Common.one_le_mul _ _ hH hH))
  ipra_enter [hi] with [hN,hH] using [PTm.subst_mul,shift_pairT]
  exact lt_congr (box_class_at _ _ _).eqSymm (.eqRefl _)
    (box_squared_length_lt (Syn.shift N) (var 0) (Syn.shift H) hN hH)

private theorem packed_in_box_radix (N e H : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (he : Γ ⊢[PRAAx] lt e (pw H N)) :
    Γ ⊢[PRAAx] packed boxDigit N (pairT e H) H ≐ e := by
  let y := pairT e H
  have positive : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt zero (inst2 boxRadix (var 0) (Syn.shift y))) := by
    ipra_enter [hi] with [hH] using [y,shift_pairT,PTm.subst_zero]
    exact lt_congr (.eqRefl _) (radix_at _ _ _).eqSymm hH
  have low : Γ ⊢[PRAAx] lt (fstT y) (Pl boxRadix N y) :=
    lt_congr (fst_pair e H).eqSymm (box_product e H N).eqSymm he
  have encoded : Γ ⊢[PRAAx] packed boxDigit N y H ≐ Cd boxRadix boxDigit N y := by
    apply sum_congr_bounded
    ipra_enter [hi] using [y,shift_pairT]
    rw [inst2_dP]
    exact (weighted_digit_body_at boxDigit _ _ _).eqTrans
      (congrMul (.eqRefl _) (box_product _ _ _).eqSymm)
  exact encoded.eqTrans ((reencode positive low).eqTrans (fst_pair e H))

/-- Encode box vectors in a larger radix for weighted congruences. -/
def embeddedCode (N e H B : PTm n) : PTm n := packed boxDigit N (pairT e H) B

theorem embedded_code_injective (N e e' H B : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le H B)
    (he : Γ ⊢[PRAAx] lt e (pw H N)) (he' : Γ ⊢[PRAAx] lt e' (pw H N))
    (same : Γ ⊢[PRAAx] embeddedCode N e H B ≐ embeddedCode N e' H B) :
    Γ ⊢[PRAAx] e ≐ e' := by
  let y := pairT e H
  let y' := pairT e' H
  have inBase : Γ ⊢[PRAAx] packed boxDigit N y H ≐ packed boxDigit N y' H := by
    apply sum_congr_bounded
    ipra_enter [hi] with [hH,hB] using [y,y',shift_pairT]
    let i : PTm (n+1) := var 0
    let K := Syn.shift H
    let C := Syn.shift B
    let v := pairT (Syn.shift e) K
    let w := pairT (Syn.shift e') K
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have liftBounds (q : PTm (n+1)) :
        Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
          lt (inst2 boxDigit (var 0) (Syn.shift (pairT q K))) (Syn.shift C)) := by
      refine .allI (.impI ?_)
      have base := box_digits_below (Syn.shift N) q K hH
      exact lt_of_lt_of_le (base.allOpen.wk.impE Prf.hyp0) (Order.shift_le hB).wk
    have move : Δ ⊢[PRAAx] packed boxDigit (Syn.shift N) v C ≐ packed boxDigit (Syn.shift N) w C := by
      have old : Δ ⊢[PRAAx] Syn.shift (embeddedCode N e H B) ≐ Syn.shift (embeddedCode N e' H B) :=
        (Order.shift_eq same).wk
      simpa only [v,w,C,K,embeddedCode,Syn.shift,subst_pairT,
        LeanProofs.IPRA.Foundations.ConstantRadixPacking.subst_packed] using old
    have left := packed_digit boxDigit (Syn.shift N) v C i (liftBounds (Syn.shift e)) hi
    have right := packed_digit boxDigit (Syn.shift N) w C i (liftBounds (Syn.shift e')) hi
    have digit := left.eqSymm.eqTrans ((congrAp2 remF (congrAp2 quoF move (.eqRefl _)) (.eqRefl _)).eqTrans right)
    exact (weighted_digit_body_at boxDigit i v K).eqTrans
      ((congrMul digit (.eqRefl _)).eqTrans (weighted_digit_body_at boxDigit i w K).eqSymm)
  exact (packed_in_box_radix N e H hH he).eqSymm.eqTrans
    (inBase.eqTrans (packed_in_box_radix N e' H hH he'))

end LeanProofs.IPRA.Combinatorics.BehrendDigitShell

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendDigitShell
export LeanProofs.IPRA.Combinatorics.BehrendDigitShell
  (boxDigit box_digit_at box_digits_below boxClass box_class_at shellRadius shellCount
   shell_cardinality embeddedCode embedded_code_injective)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendDigitShell
