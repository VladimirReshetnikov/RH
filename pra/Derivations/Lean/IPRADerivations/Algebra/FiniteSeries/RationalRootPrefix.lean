import IPRADerivations.Algebra.FiniteSeries.RationalRootFold
import IPRADerivations.Algebra.FiniteSeries.RationalRootProduct

/-! # Comparing a rational prefix with a modular coefficient table

Only the terms below the given length are observed. The rational inputs
need to be integral only after clearing by the power indexed by degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scaledPrefix (p k F R S X N A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    scaledEntry (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift X) (var 0) (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0)))
omit [Coefficients] in
ipra_subst scaledPrefix [Syn.subst_shift,Syn.shift_subst,subst_scaledEntry,subst_entry]

theorem scaled_prefix_at {p k F R S X N A B i : PTm n}
    (h : Γ ⊢[PRAAx] scaledPrefix p k F R S X N A B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i (entry A i) (entry B i) := by
  ipra_elim h at i with [hi] using [scaledPrefix,subst_scaledEntry,subst_entry]

theorem scaled_prefix_read {p k F R S X d A B i : PTm n}
    (h : Γ ⊢[PRAAx] scaledPrefix p k F R S X (succ d) A B) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry B i ≐ entry (scaledRationalSeries p k F R S X d A) i :=
  (scaled_prefix_at h (Common.lt_succ_of_le hi)).andE₂.eqTrans
    (scaled_rational_at _ _ _ _ _ _ _ _ _ hi).eqSymm

theorem scaled_entry_product [ModularCoefficients] {p k F R S X i j m x y a b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hx : Γ ⊢[PRAAx] scaledEntry p k F R S X i x a)
    (hy : Γ ⊢[PRAAx] scaledEntry p k F R S X j y b) (hm : Γ ⊢[PRAAx] m ≐ i+j) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X m (multiply x y) (coeffMul (pw p k) F R S a b) := by
  ipra_rw [hm] using [subst_scaledEntry]
  refine scaled_entry_congr (.eqRefl _) (mul_pair_congr _ _ _ _ hx.andE₂ hy.andE₂) ?_
  exact scaled_rational_product _ _ _ _ _ _ _ _ _ _ hp hq hF hR hx.andE₁ hy.andE₁

#print axioms scaled_prefix_at
#print axioms scaled_prefix_read
#print axioms scaled_entry_product

end LeanProofs.IPRA.Algebra.FiniteSeries
