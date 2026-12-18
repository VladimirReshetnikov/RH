import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomSupport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomQuotient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedInvariantFrames
import IPRADerivations.Core.InductTactics

/-! # Hom support is closed under quotients and extensions

For a block triangular source with a sum of copies of C in the first
block, support on C is equivalent to support of the last block on C. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N n₀ m t l d D X T W C : PTm n}

theorem trivial_copies (k : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] homCount p m d W C ≐ one) :
    Γ ⊢[PRAAx] homCount p m (d*k) W (copies p d k C) ≐ one := by
  have a := le_trans Common.one_le_two hp
  ipra_induct k using [subst_homCount,subst_copies]
  · refine trivial_of_zero a ?_
    ipra_enter [hv,_e] using [subst_size,subst_mul,subst_copies]
    exact width_zero hv (IPRA.mul_zero _)
  ipra_step [ih] with [hp,hd,h,a] using [subst_homCount,subst_copies]
  ipra_rw [copies_append _ _ a hd] using [subst_homCount]
  exact trivial_extension _ hp (mul_succ _ _) ih h

theorem homSupport_copies (N k C : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] homSupport p N (d*k) d (copies p d k C) C ≐ one := by
  refine homSupport_intro ?_
  ipra_enter [_hm] with [hp,hd] using [subst_testTargets,subst_copies]
  refine testTargets_intro ?_
  ipra_enter [_hw,h] with [hp,hd] using [subst_size,subst_homCount,subst_copies]
  exact trivial_copies _ hp hd h

theorem homSupport_quotient (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] n₀ ≐ l+t)
    (h : Γ ⊢[PRAAx] homSupport p N n₀ d (triangular p n₀ l t D X T) C ≐ one) :
    Γ ⊢[PRAAx] homSupport p N t d T C ≐ one := by
  refine homSupport_intro ?_
  ipra_enter [hm] with [hp,hn,h] using [subst_testTargets,subst_homSupport,subst_triangular]
  have a := homSupport_dimension h hm
  refine testTargets_intro ?_
  ipra_enter [hw,e] with [hp,hn,a] using [subst_size,subst_homCount,subst_testTargets,subst_triangular]
  exact trivial_quotient hp hn (testTargets_at a hw e)

theorem homSupport_extension (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] n₀ ≐ l+t)
    (a : Γ ⊢[PRAAx] homSupport p N l d D C ≐ one)
    (b : Γ ⊢[PRAAx] homSupport p N t d T C ≐ one) :
    Γ ⊢[PRAAx] homSupport p N n₀ d (triangular p n₀ l t D X T) C ≐ one := by
  refine homSupport_intro ?_
  ipra_enter [hm] with [hp,hn,a,b] using [subst_testTargets,subst_homSupport,subst_triangular]
  have s := homSupport_dimension a hm
  have t := homSupport_dimension b hm
  refine testTargets_intro ?_
  ipra_enter [hw,e] with [hp,hn,s,t] using [subst_size,subst_homCount,subst_testTargets,subst_triangular]
  exact trivial_extension _ hp hn (testTargets_at s hw e) (testTargets_at t hw e)

#print axioms homSupport_copies
#print axioms homSupport_quotient
#print axioms homSupport_extension

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
