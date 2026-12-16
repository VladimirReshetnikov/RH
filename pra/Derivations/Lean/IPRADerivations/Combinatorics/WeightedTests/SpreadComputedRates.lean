import IPRADerivations.Combinatorics.WeightedTests.SpreadComputedAllowance

/-! # Verify the weighted family from the local budgets

The reference counts are the only input that sums over a label.
With count scale P/L each reciprocal gets the factor L, and
the budget is tested at L times the target. This preserves the
individual norm estimates without any rounding of the scale. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {r : Rates} {tag out U g : PTm 2} {N J P L t x A C i : PTm n}

def localCosts (r : Rates) (tag : PTm 2) (N t x A C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 r.v (var 0) (Syn.shift x)) ⋏
    le one (inst2 r.d (var 0) (Syn.shift x)) ⋏
    le one (inst2 r.e (var 0) (Syn.shift x)) ⋏
    budget (Syn.shift t) (inst2 tag (var 0) (Syn.shift x)) (Syn.shift A)
      (inst2 r.R (var 0) (Syn.shift x) * inst2 r.u (var 0) (Syn.shift x))
      (inst2 r.v (var 0) (Syn.shift x) * Syn.shift C) (inst2 r.e (var 0) (Syn.shift x)))

ipra_subst localCosts [Syn.shift_subst,Syn.subst_shift]

theorem positive_multiplier (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] r.localCosts tag N t x A C) :
    Γ ⊢[PRAAx] le one (r.multiplier N P x) := by
  apply denominator_pos
  ipra_enter [hi] with [hp] using [subst_inst2,subst_pairT]
  have b := h.allOpen.wk.impE hi
  refine le_congr (.eqRefl _) (r.factors_at _ _ _).eqSymm ?_
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _
    (Common.one_le_mul _ _ b.andE₁ hp) b.andE₂.andE₁) b.andE₂.andE₂.andE₁

theorem computed_rows (P Q : PTm n) (labels : Γ ⊢[PRAAx] le (pw J (num 4)) t)
    (h : Γ ⊢[PRAAx] r.localCosts tag N t x A (L * C)) :
    Γ ⊢[PRAAx] rows tag r.weights (scaled (reciprocal r.d)) N x (data N P Q t x) (pairT L (pairT N x))
      t P (denominator r.d N x) J A (r.multiplier N P x * (Q * C)) := by
  unfold rows
  ipra_enter [hi] with [labels] using [subst_scale,subst_inst2,subst_data,subst_pairT,
    subst_multiplier,subst_denominator]
  have b := (h.allOpen.wk.impE hi).andE₂.andE₂
  have ref := reciprocal_mul r.d (Syn.shift x) hi
  ipra_rw [weights_at,scaled_at] using [subst_inst2,subst_scale]
  have rate := allowance_rate (Syn.shift Q) labels b.andE₁ (le_congr (.eqRefl _) ref (le_refl _))
    (r.clear (Syn.shift P) _ hi) b.andE₂
  simp only [Syn.shift,PTm.subst_mul] at rate
  exact le_congr (.eqRefl _) (by ipra_pow_eq) rate

def bounds (r : Rates) (tag out : PTm 2) (N M J P L t x A C : PTm n) :=
  le one P ⋏ le one J ⋏ le (pw J (num 4)) t ⋏
  covers out N M x ⋏ covers tag N J x ⋏
  counts tag (scaled (reciprocal r.d)) N J x (pairT L (pairT N x)) t P (denominator r.d N x) ⋏
  r.localCosts tag N t x A (L * C)

theorem test {M Q y z : PTm n} (h : Γ ⊢[PRAAx] r.bounds tag out N M J P L t x A C)
    (dom : Γ ⊢[PRAAx] dominatesPortion out r.weights (scaled U) g N M x
      (data N P Q t x) (pairT (r.multiplier N P x) y) z) :
    Γ ⊢[PRAAx] (r.family tag out N J P L Q t x).test U g M y z t A (Q * C) := by
  unfold bounds at h
  ipra_rcases h as ⟨hp,hJ,labels,output,range,cap,cost⟩
  refine .andI (positive_multiplier hp cost) (.andI hp (.andI hJ (.andI ?_
    (.andI output (.andI dom (.andI range (.andI cap (computed_rows P Q labels cost))))))))
  ipra_enter [hi]
  exact (cost.allOpen.wk.impE hi).andE₂.andE₁

#print axioms positive_multiplier
#print axioms computed_rows
#print axioms test

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
