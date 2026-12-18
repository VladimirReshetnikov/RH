import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCounts
import IPRADerivations.Foundations.PrefixSum

/-! # Completion counts for an arbitrary packed prefix

For a fixed list of i columns, sum the independence test over h new
columns. Each independent prefix has the same number of completions,
the product over the remaining positions. A dependent prefix has none. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.PrefixSum (extensions subst_extensions uniform subst_uniform)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i h t : PTm n}

def extensionCount (p N i h t : PTm n) :=
  extensions (sgB keep) t (pw (pw p N) i) (pw (pw p N) h) (data p N (i+h))

def extensionProduct (p N i h : PTm n) :=
  ap2 (prodF (offB choicesBody)) h (pairT i (pairT p N))

ipra_subst extensionCount [subst_extensions,subst_data]
ipra_subst extensionProduct

private theorem uniform_choices (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] uniform (sgB keep) (sgB keep) (pw (pw p N) i) (pw p N)
      (data p N (succ i)) (data p N i) (monus (pw p N) (pw p i)) := by
  unfold uniform
  ipra_enter [ht] with [hp,hi] using [Fermat.subst_prime,subst_extensions,subst_data]
  rw [inst2_sgB]
  exact choices hp hi ht

theorem extensionCount_zero (p N i t : PTm n) :
    Γ ⊢[PRAAx] extensionCount p N i zero t ≐ inst2 (sgB keep) t (data p N i) := by
  unfold extensionCount
  ipra_rw [pw_zero,add_zero] using [subst_extensions,subst_data]
  exact Foundations.PrefixSum.single _ _ _ _

theorem extensionCount_succ (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] lt (i+h) N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) :
    Γ ⊢[PRAAx] extensionCount p N i (succ h) t ≐
      monus (pw p N) (pw p (i+h)) * extensionCount p N i h t := by
  unfold extensionCount
  ipra_rw [pw_succ,add_succ] using [subst_extensions,subst_data]
  refine Foundations.PrefixSum.step _ _ _ _ _ _ _ ht ?_
  ipra_rw [(pw_add (pw p N) i h).eqSymm] using [subst_uniform]
  exact uniform_choices hp hi

theorem extensionProduct_succ (p N i h : PTm n) :
    Γ ⊢[PRAAx] extensionProduct p N i (succ h) ≐
      extensionProduct p N i h * monus (pw p N) (pw p (i+h)) :=
  (prod_succ _ _ _).eqTrans (congrMul (.eqRefl _) ((inst2_offB_pair _ _ _ _).eqTrans (choices_at _ _ _)))

private theorem position {j : PTm n} (hi : Γ ⊢[PRAAx] le (i+h) N) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] lt (i+j) N :=
  le_trans (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hj)) hi

theorem extension_count (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] le (i+h) N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) :
    Γ ⊢[PRAAx] extensionCount p N i h t ≐
      extensionProduct p N i h * inst2 (sgB keep) t (data p N i) := by
  ipra_induct_upto h using [subst_extensionCount,subst_extensionProduct,subst_inst2,subst_data]
  · exact (extensionCount_zero _ _ _ _).eqTrans ((congrMul (prod_zero _ _) (.eqRefl _)).eqTrans
      (one_mul _)).eqSymm
  ipra_step [ih,hj] with [hp,hi,ht] using [Fermat.subst_prime,subst_extensionCount,
    subst_extensionProduct,subst_inst2,subst_data]
  refine (extensionCount_succ hp (position hi hj) ht).eqTrans ((congrMul (.eqRefl _) ih).eqTrans ?_)
  ipra_rw [extensionProduct_succ]
  ipra_ring

theorem extension_positive (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le (i+h) N) :
    Γ ⊢[PRAAx] le one (extensionProduct p N i h) := by
  refine Common.one_le_of_pos (prod_pos_bounded _ _ _ ?_)
  ipra_enter [hj] with [hp,hi]
  apply Common.pos_of_one_le
  refine le_congr (.eqRefl _) ((inst2_offB_pair _ _ _ _).eqTrans (choices_at _ _ _)).eqSymm ?_
  apply Common.one_le_monus_of_lt
  have h1 := le_trans Common.one_le_two hp
  refine lt_of_lt_of_le ?_ (pw_le_pw_exp h1 (position hi hj))
  exact lt_congr (Common.mul_one_right _) (pw_succ _ _).eqSymm
    (Order.mul_lt_mul_left (pw_one_le h1 _) hp)

/-- The product of the remaining choices from an i-column prefix
up to a full basis in dimension N. -/
def completionProduct (p N i : PTm n) := extensionProduct p N i (monus N i)

ipra_subst completionProduct [subst_extensionProduct]

theorem completion_positive (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] le one (completionProduct p N i) :=
  extension_positive hp (le_congr (eq_add_of_le hi) (.eqRefl _) (le_refl _))

theorem completion_full (p N : PTm n) : Γ ⊢[PRAAx] completionProduct p N N ≐ one :=
  (congrAp2 _ (monus_self N) (.eqRefl _)).eqTrans (prod_zero _ _)

theorem completion_count (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] le i N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) :
    Γ ⊢[PRAAx] extensions (sgB keep) t (pw (pw p N) i) (pw (pw p N) (monus N i)) (data p N N) ≐
      completionProduct p N i * inst2 (sgB keep) t (data p N i) := by
  refine Prf.eqTrans ?_ (extension_count hp (le_congr (eq_add_of_le hi) (.eqRefl _) (le_refl _)) ht)
  exact congrAp2 _ (.eqRefl _) (congrPairT (.eqRefl _) (congrPairT (.eqRefl _)
    (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) (eq_add_of_le hi)))))

#print axioms extension_count
#print axioms completion_positive
#print axioms completion_full
#print axioms completion_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
