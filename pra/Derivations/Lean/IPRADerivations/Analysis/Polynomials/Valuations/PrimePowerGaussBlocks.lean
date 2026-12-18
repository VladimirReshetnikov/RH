import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.Polynomials.Valuations.PrimePowerGaussDrop

/-!
# Summing prime-power Gauss drops in dyadic blocks

On [L,2L) the weight h+2 is at most 3L. If the last minimizing index
at every level h there is at least (p−1)p^h / (C(h+2)), the Gauss
valuation drops by at least 1/(6C) over the block.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v w j b L K m x p C a z : PTm n} {f : PTm 2}

private theorem start (v : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] valLE (valAdd v (valFin zero b)) v :=
  valLE_trans (valAdd_mono (valLE_refl _) (valLE_valFin zero b zero one hb (le_refl _)
    (by ipra_le (sl (le_refl zero))))) (valAdd_zero_right v).andE₁

private theorem advance (hb : Γ ⊢[PRAAx] le one b)
    (step : Γ ⊢[PRAAx] valLE (valAdd v (valFin one b)) u)
    (ih : Γ ⊢[PRAAx] valLE (valAdd u (valFin j b)) w) :
    Γ ⊢[PRAAx] valLE (valAdd v (valFin (succ j) b)) w := by
  have e := valAdd_valFin one b j b hb hb
  have h := valEq_valFin (succ j) b (one*b + j*b) (b*b) hb (Common.one_le_mul _ _ hb hb)
    (by ipra_ring)
  exact valLE_trans (valAdd_mono (valLE_refl _) (valLE_trans h.andE₁ e.andE₂))
    (valLE_trans (valAdd_assoc _ _ _).andE₂ (valLE_trans (valAdd_mono step (valLE_refl _)) ih))

/-- All indices on the indicated interval exceed the budget, possibly with equality. -/
def costly (f : PTm 2) (m x p C a z : PTm n) :=
  Fm.all (le (Syn.shift a) (var 0) ⟶ lt (var 0) (Syn.shift z) ⟶
    le (denom (Syn.shift p) (var 0)) (Syn.shift C*(var 0 + two)*
      gaussMaxIdx f (Syn.shift m) (Syn.shift x) one (denom (Syn.shift p) (var 0))))

@[simp] theorem subst_costly {k : ℕ} (σ : Fin n → PTm k) (f : PTm 2) (m x p C a z : PTm n) :
    (costly f m x p C a z).subst σ = costly f (Syn.subst σ m) (Syn.subst σ x)
      (Syn.subst σ p) (Syn.subst σ C) (Syn.subst σ a) (Syn.subst σ z) := by
  simp [costly, Syn.subst_shift, Syn.shift_subst]

/-- The reciprocal of the drop guaranteed on a full block. -/
def scale (C : PTm n) := two * (C * succ two)

@[simp] theorem subst_scale {k : ℕ} (σ : Fin n → PTm k) (C : PTm n) :
    Syn.subst σ (scale C) = scale (Syn.subst σ C) := by
  simp [scale]

theorem scale_pos (hC : Γ ⊢[PRAAx] le one C) : Γ ⊢[PRAAx] le one (scale C) :=
  Common.one_le_two_mul _ (Common.one_le_mul _ _ hC (Common.one_le_succ _))

private theorem drop_at {k : PTm n} (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one (C*(succ two*L))) (hL : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le a L) (hi : Γ ⊢[PRAAx] le (two*L) z)
    (h : Γ ⊢[PRAAx] costly f m x p C a z) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m x one (denom p (succ (L+k))))
      (valFin one (two*(C*(succ two*L))))) (gaussVal f m x one (denom p (L+k))) := by
  have low : Γ ⊢[PRAAx] le a (L+k) := by ipra_le sl lo + sl (zero_le k)
  have high : Γ ⊢[PRAAx] lt (L+k) z := by ipra_le sl hk + sl hi
  ipra_specialize h at (L+k) as bad with [low, high] using [costly,subst_denom,subst_gaussMaxIdx]
  have bound : Γ ⊢[PRAAx] le (L+k+two) (succ two*L) := by ipra_le sl hk + sl hL
  exact drop f x (L+k) hp hm hb (le_trans bad (mul_le_mul_right _ (mul_le_mul_left _ bound)))

private theorem partial_block (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hC : Γ ⊢[PRAAx] le one C) (hL : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le a L) (hi : Γ ⊢[PRAAx] le (two*L) z)
    (h : Γ ⊢[PRAAx] costly f m x p C a z) (hK : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m x one (denom p (L+K)))
      (valFin K (two*(C*(succ two*L))))) (gaussVal f m x one (denom p L)) := by
  have hb := Common.one_le_mul _ _ hC (Common.one_le_mul _ _ (Common.one_le_succ two) hL)
  ipra_induct_upto K (valLE_QF _ _) using [subst_valLE,subst_valFin,subst_valAdd,subst_gaussVal,subst_denom]
  · ipra_rw [add_zero] using [subst_valLE,subst_valAdd,subst_gaussVal,subst_denom]
    exact start _ (Common.one_le_two_mul _ hb)
  · ipra_step [ih, hk] with [hp, hm, hb, hL, lo, hi, h, hK] using
      [subst_valLE,subst_valFin,subst_valAdd,subst_gaussVal,subst_denom,subst_costly]
    ipra_scope k sh Δ shifting [L,m,x,p,C,a,z]
    ipra_rw [add_succ] using [subst_valLE,subst_valAdd,subst_gaussVal,subst_denom]
    exact advance (Common.one_le_two_mul _ hb)
      (drop_at hp hm hb hL lo hi h (lt_of_lt_of_le hk hK)) ih

theorem block (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hC : Γ ⊢[PRAAx] le one C) (hL : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le a L) (hi : Γ ⊢[PRAAx] le (two*L) z)
    (h : Γ ⊢[PRAAx] costly f m x p C a z) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m x one (denom p (two*L)))
      (valFin one (scale C))) (gaussVal f m x one (denom p L)) := by
  have e : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  ipra_rw [e] using [subst_valLE,subst_valAdd,subst_gaussVal,subst_denom]
  have hb := Common.one_le_mul _ _ hC (Common.one_le_mul _ _ (Common.one_le_succ two) hL)
  refine valLE_trans (valAdd_mono (valLE_refl _) (valLE_valFin _ _ _ _
    (scale_pos hC) (Common.one_le_two_mul _ hb) ?_)) (partial_block hp hm hC hL lo hi h (le_refl _))
  unfold scale
  ipra_le sl (le_refl zero)

private theorem next_block {k : PTm n} (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hC : Γ ⊢[PRAAx] le one C) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] costly f m x p C L (L*pw two K)) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m x one (denom p (L*pw two (succ k))))
      (valFin one (scale C))) (gaussVal f m x one (denom p (L*pw two k))) := by
  have h1 := Common.one_le_of_pos (Common.pos_pw (Γ := Γ) Common.two_pos k)
  have lo : Γ ⊢[PRAAx] le L (L*pw two k) := by ipra_le 𝔞 L*sl h1
  have e : Γ ⊢[PRAAx] L*pw two (succ k) ≐ two*(L*pw two k) := by
    ipra_lc 𝔞 L*natEq (pw_succ two k)
  have hi := mul_le_mul_left L (pw_le_pw_exp Common.one_le_two hk)
  ipra_rw [e] at hi using [subst_le]
  ipra_rw [e] using [subst_valLE,subst_valAdd,subst_gaussVal,subst_denom]
  exact block hp hm hC (le_trans hL lo) lo hi h

/-- Uniform estimate over K consecutive dyadic blocks. -/
theorem blocks (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hC : Γ ⊢[PRAAx] le one C) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] costly f m x p C L (L*pw two K)) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m x one (denom p (L*pw two K)))
      (valFin K (scale C))) (gaussVal f m x one (denom p L)) := by
  ipra_induct_upto K (valLE_QF _ _) using
    [subst_valLE,subst_valFin,subst_valAdd,subst_gaussVal,subst_denom,subst_scale,pw,subst_ap2]
  · ipra_rw [pw_zero,Common.mul_one_right] using [subst_valLE,subst_valAdd,subst_gaussVal,subst_denom]
    exact start _ (scale_pos hC)
  · ipra_step [ih, hk] with [hp, hm, hC, hL, h] using
      [subst_valLE,subst_valFin,subst_valAdd,subst_gaussVal,subst_denom,subst_scale,subst_costly,pw,subst_ap2]
    exact advance (scale_pos hC) (next_block hp hm hC hL h hk) ih

/-- The last possible exponent plus one depends only on L,C,B. -/
def limit (L C B : PTm n) := L * pw two (succ (B*scale C))

@[simp] theorem subst_limit {k : ℕ} (σ : Fin n → PTm k) (L C B : PTm n) :
    Syn.subst σ (limit L C B) = limit (Syn.subst σ L) (Syn.subst σ C) (Syn.subst σ B) := by
  simp [limit,pw,subst_ap2]

theorem not_costly {B : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hC : Γ ⊢[PRAAx] le one C) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] valLE (gaussVal f m x one (denom p L)) (valFin B one))
    (h : Γ ⊢[PRAAx] costly f m x p C L (limit L C B)) : Γ ⊢[PRAAx] Fm.bot := by
  have hm := gaussVal_one_le_of_isFin f x one (denom p L)
    (valIsFin_of_valLE_fin cap (valFin_isFin B one))
  have e := valLE_trans (blocks hp hm hC hL h) cap
  have b := valLE_valFin_elim (scale_pos hC) (le_refl _) (valLE_trans (valAdd_le_right _ _) e)
  ipra_rw [Common.mul_one_right] at b using [subst_le]
  exact lt_irrefl _ _ b

#print axioms block
#print axioms blocks
#print axioms not_costly

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss
