import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Step

/-!
# Adding the cost increments over the coordinates

Spend 1/((s+2)C) at each step. Every intermediate total is then
at most B+1, and the final increase is at most 1/C. The precision
and the root order bound are fixed before the first step.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y z K u v w s t C B : PTm n}

theorem start (x K v : PTm n) : Γ ⊢[PRAAx] controlled x x K (valNatMul zero v) := by
  refine .andI ?_ (valAdd_le_left _ _)
  ipra_enter [hk] using [subst_valLE,subst_valAdd,subst_inst2,subst_valNatMul]
  exact valAdd_le_left _ _

private theorem combine {a b c : PTm n} (h : Γ ⊢[PRAAx] valLE b (valAdd a u))
    (g : Γ ⊢[PRAAx] valLE c (valAdd b v)) (l : Γ ⊢[PRAAx] valLE (valAdd u v) w) :
    Γ ⊢[PRAAx] valLE c (valAdd a w) :=
  valLE_trans g (valLE_trans (valAdd_mono h (valLE_refl _))
    (valLE_trans (valAdd_assoc _ _ _).andE₁ (valAdd_mono (valLE_refl _) l)))

theorem chain (a : Γ ⊢[PRAAx] controlled x y K u) (b : Γ ⊢[PRAAx] controlled y z K v)
    (e : Γ ⊢[PRAAx] valLE (valAdd u v) w) : Γ ⊢[PRAAx] controlled x z K w := by
  refine .andI ?_ (combine a.andE₂ b.andE₂ e)
  ipra_enter [hk] with [a,b,e] using [subst_controlled,subst_valLE,subst_valAdd,subst_inst2]
  exact combine (controlled_at a hk) (controlled_at b hk) e

theorem widen (a : Γ ⊢[PRAAx] controlled x y K u) (e : Γ ⊢[PRAAx] valLE u v) :
    Γ ⊢[PRAAx] controlled x y K v := by
  refine .andI ?_ (valLE_trans a.andE₂ (valAdd_mono (valLE_refl _) e))
  ipra_enter [hk] with [a,e] using [subst_controlled,subst_valLE,subst_valAdd,subst_inst2]
  exact valLE_trans (controlled_at a hk) (valAdd_mono (valLE_refl _) e)

def precision (s C : PTm n) := (s+two)*C
ipra_subst precision

def allowance (s C t : PTm n) := valNatMul t (valFin one (precision s C))
ipra_subst allowance [subst_valNatMul,subst_valFin,subst_precision]

theorem precision_ge (s : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le two (precision s C) := by
  unfold precision
  ipra_le 𝔞 (s+two)*sl hC + sl (zero_le s)

theorem allowance_le (hC : Γ ⊢[PRAAx] le one C) (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] valLE (allowance s C t) (valFin one C) := by
  have h := le_trans Common.one_le_two (precision_ge s hC)
  refine valLE_trans (valNatMul_valFin _ _ h).andE₁ (valLE_valFin _ _ _ _ h hC ?_)
  unfold precision
  ipra_le 𝔞 C*sl ht + sl (zero_le (two*C))

theorem keep_cap (hC : Γ ⊢[PRAAx] le one C) (ht : Γ ⊢[PRAAx] le t s)
    (cap : Γ ⊢[PRAAx] valLE (valSum costs K x) (valFin B one))
    (a : Γ ⊢[PRAAx] controlled x y K (allowance s C t)) :
    Γ ⊢[PRAAx] valLE (valSum costs K y) (valFin (succ B) one) := by
  have e := valLE_valFin (Γ := Γ) one C one one hC (le_refl _) (by ipra_le sl hC)
  refine valLE_trans a.andE₂ (valLE_trans
    (valAdd_mono cap (valLE_trans (allowance_le hC ht) e))
    (valLE_trans (CyclotomicAverage.same_denominator B one (le_refl one)).andE₁ ?_))
  exact (valEq_valFin _ _ _ _ (le_refl _) (le_refl _) (by ipra_ring)).andE₁

#print axioms start
#print axioms chain
#print axioms widen
#print axioms precision_ge
#print axioms allowance_le
#print axioms keep_cap

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
