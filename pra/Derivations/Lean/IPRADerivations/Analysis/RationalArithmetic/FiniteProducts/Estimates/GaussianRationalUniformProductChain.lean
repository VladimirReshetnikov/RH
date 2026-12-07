import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductChain
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderCertificates

/-!
# Uniform error and radius for a sampled product chain

With a common edge numerator A and factor radius R ≥ 1, the finite
error numerator is bounded by N A R^N. This permits choosing a single
precision for all of the sampled edges.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalProductChain

open_ipra
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalMetric (distanceBounded bounded subst_distanceBounded subst_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def errorBody : PTm 2 := fstT (var 1)
private def radiusBody : PTm 2 := sndT (var 1)

private def uniformBudget (A R k : PTm n) : PTm n :=
  chainBudget errorBody radiusBody k (pairT A R)

ipra_subst uniformBudget

private theorem read_error (A R k : PTm n) :
    Γ ⊢[PRAAx] inst2 errorBody k (pairT A R) ≐ A := by
  simpa only [errorBody,inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
    fst_pair (Γ := Γ) A R

private theorem read_radius (A R k : PTm n) :
    Γ ⊢[PRAAx] inst2 radiusBody k (pairT A R) ≐ R := by
  simpa only [radiusBody,inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
    snd_pair (Γ := Γ) A R

private theorem uniform_budget_step (A R k : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (ih : Γ ⊢[PRAAx] le (uniformBudget A R k) (k*A*pw R k)) :
    Γ ⊢[PRAAx] le (uniformBudget A R (succ k)) (succ k*A*pw R (succ k)) := by
  have step := natEq ((budget_succ (Γ := Γ) errorBody radiusBody k (pairT A R)).eqTrans
    (congrAdd (read_error A R k) (congrMul (read_radius A R k) (.eqRefl _))))
  have p := natEq (pw_succ (Γ := Γ) R k)
  have h1 := pw_one_le hR (succ k)
  ipra_le Groth.ι (Q.mk Γ R) * sl ih + Groth.ι (Q.mk Γ A) * sl h1 using
    unfold uniformBudget; rw [step, p]; ring

private theorem uniform_budget_le (A R N : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (uniformBudget A R N) (N*A*pw R N) := by
  ipra_qfind_upto N with
    (le (uniformBudget (Syn.shift A) (Syn.shift R) (var 0)) (var 0 * Syn.shift A * pw (Syn.shift R) (var 0)))
    (le_QF _ _) [pw]
  · ipra_le 0 using
      unfold uniformBudget; rw [natEq (budget_zero (Γ := Γ) errorBody radiusBody (pairT A R))]; ipra_simps; ring
  · ipra_step [ih, _hk] with [hR]
    exact uniform_budget_step _ _ (var 0) hR ih

/-- All sampled edges have error at most A/D and factor radius at most R. -/
def uniformEdges (X E : PTm 2) (N x y A R D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    distanceBounded (inst2 X (succ (var 0)) (Syn.shift x))
      (qmul (inst2 X (var 0) (Syn.shift x)) (inst2 E (var 0) (Syn.shift y)))
      (Syn.shift A) (Syn.shift D) ⋏
    bounded (inst2 E (var 0) (Syn.shift y)) (Syn.shift R) one)

ipra_subst uniformEdges [Syn.subst_shift,Syn.shift_subst,one]

set_option maxHeartbeats 130000 in
/-- Compose sampled edges using a uniform error and radius. -/
theorem product_chain_uniform (X E : PTm 2) (N x y A R D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] canonical (inst2 X zero x))
    (h : Γ ⊢[PRAAx] uniformEdges X E N x y A R D) :
    Γ ⊢[PRAAx] distanceBounded (inst2 X N x) (qmul (inst2 X zero x) (qprod E N y)) (N*A*pw R N) D := by
  have chain : Γ ⊢[PRAAx] edges X E errorBody radiusBody N x y (pairT A R) D := by
    ipra_enter [hk]
    have opened := h.allOpen.wk.impE hk
    simp only [Syn.shift] at opened
    exact .andI
      (distance_congr (.eqRefl _) (.eqRefl _) (read_error _ _ (var 0)).eqSymm (.eqRefl _) opened.andE₁)
      (bound_congr (.eqRefl _) (read_radius _ _ (var 0)).eqSymm (.eqRefl _) opened.andE₂)
  exact distance_radius_mono_same hd (uniform_budget_le A R N hR)
    (product_chain X E errorBody radiusBody N x y (pairT A R) D hd hx chain)

end LeanProofs.IPRA.Analysis.GaussianRationalProductChain
