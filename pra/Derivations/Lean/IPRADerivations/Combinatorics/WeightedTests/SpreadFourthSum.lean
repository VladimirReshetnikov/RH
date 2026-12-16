import IPRADerivations.Combinatorics.WeightedTests.SpreadFiberEstimate
import IPRADerivations.Combinatorics.WeightedTests.SpreadPairProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadFourthBudgets

/-! # Sum a fourth-power estimate for weighted pairs

Clear the reference denominators with a common numerator Y. Charge
one power of t for the number of labels and four for the product
bound. The other j + 2 powers come from the fiber estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
section

variable {t j J A B W P Y V d e D : PTm n}

def scale (t j P Y : PTm n) := pw (P * Y) (num 4) * pw t (j + two)

ipra_subst scale

theorem fourth_rate (labels : Γ ⊢[PRAAx] le (pw J (num 4)) t)
    (positiveGain : Γ ⊢[PRAAx] le one e) (ref : Γ ⊢[PRAAx] le Y (d * V))
    (product : Γ ⊢[PRAAx] le (P * W * d * e) (t * D))
    (cost : Γ ⊢[PRAAx] budget t j A D B e) :
    Γ ⊢[PRAAx] le (scale t j P Y * pw (J * A * W) (num 4)) (pw (B * V) (num 4)) := by
  have h : Γ ⊢[PRAAx] le (P * Y * (J * A * W) * e) (J * t * (A * D) * V) := by
    have h₀ : Γ ⊢[PRAAx] le (P * Y * (J * A * W) * e) (J * A * V * (P * W * d * e)) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (P * (J * A * W) * e) ref)
    exact le_trans h₀ (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (J * A * V) product))
  apply Common.mul_cancel_le (pw_one_le positiveGain (num 4))
  unfold scale
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_left (pw t (j + two)) (pw_le_pw (num 4) h))) ?_
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_right (pw t (j + num 6) * pw (A * D) (num 4) * pw V (num 4)) labels)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_right (pw V (num 4)) cost)

#print axioms fourth_rate

end

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {tag W V : PTm 2} {N J z x y t P Y A B : PTm n}

def scales : PTm 2 :=
  scale (fstT (var 1)) (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

theorem scales_at (t j P Y : PTm n) :
    Γ ⊢[PRAAx] inst2 scales j (pairT t (pairT P Y)) ≐ scale t j P Y := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT t (pairT P Y)] scales ≐ _
  simp only [scales,subst_scale,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_scale]

def counts (tag V : PTm 2) (N J z y t P Y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    le (pw (mass tag V (Syn.shift N) (var 0) (Syn.shift z) (Syn.shift y)) (num 4))
      (scale (Syn.shift t) (var 0) (Syn.shift P) (Syn.shift Y)))

def rows (tag W V : PTm 2) (N z x y t P Y J A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (scale (Syn.shift t) (inst2 tag (var 0) (Syn.shift z)) (Syn.shift P) (Syn.shift Y) *
      pw (Syn.shift J * Syn.shift A * inst2 W (var 0) (Syn.shift x)) (num 4))
      (pw (Syn.shift B * inst2 V (var 0) (Syn.shift y)) (num 4)))

ipra_subst counts [Syn.shift_subst,Syn.subst_shift]
ipra_subst rows [Syn.shift_subst,Syn.subst_shift]

theorem scale_pos (j : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hp : Γ ⊢[PRAAx] le one (P * Y)) : Γ ⊢[PRAAx] le one (scale t j P Y) :=
  le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul (pw_one_le hp _) (pw_one_le ht _))

theorem fourth_sum (ht : Γ ⊢[PRAAx] le one t) (hp : Γ ⊢[PRAAx] le one (P * Y))
    (hJ : Γ ⊢[PRAAx] le one J) (range : Γ ⊢[PRAAx] covers tag N J z)
    (cap : Γ ⊢[PRAAx] counts tag V N J z y t P Y)
    (h : Γ ⊢[PRAAx] rows tag W V N z x y t P Y J A B) :
    Γ ⊢[PRAAx] le (A * ap2 (sumF W) N x) B := by
  refine sum_of_rates (T := scales) (t := pairT t (pairT P Y)) (k := num 4)
    (V := V) (y := y) (by ipra_le!) hJ range ?_ ?_
  · unfold limits
    ipra_enter [hj] with [ht,hp]
    ipra_rw [scales_at] using [subst_mass]
    exact .andI (scale_pos _ ht hp) (cap.allOpen.wk.impE hj)
  · unfold rates
    ipra_enter [hi]
    ipra_rw [scales_at] using [subst_inst2]
    exact h.allOpen.wk.impE hi

#print axioms scales_at
#print axioms fourth_sum

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
