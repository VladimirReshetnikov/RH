import IPRADerivations.Foundations.HistogramProductBound

/-! # Comparing products of factorials by excess above each threshold

Replace every factor of a factorial above k by k+1. Increasing k by
one multiplies a product of these truncated factorials by a power of
(k+2)/(k+1). The exponent counts all boxes above the new threshold.
Clearing the denominators gives a comparison without sorting either list. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Combinatorics.FactorialMajorization

open_ipra
open LeanProofs.IPRA.Foundations.NaturalHistogram (ratio_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k : PTm n}

def truncated (m k : PTm n) :=
  ap2 factF (monus m (monus m k)) zero * pw (succ k) (monus m k)

ipra_subst truncated

theorem truncated_zero (m : PTm n) : Γ ⊢[PRAAx] truncated m zero ≐ one := by
  unfold truncated
  ipra_rw [monus_zero, monus_self, fact_zero, pw_base_one, one_mul]

theorem truncated_full (h : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] truncated m k ≐ ap2 factF m zero := by
  have hz : Γ ⊢[PRAAx] monus m k ≐ zero := h
  unfold truncated
  ipra_rw [hz, monus_zero, pw_zero, Common.mul_one_right]

theorem truncated_step (m k : PTm n) :
    Γ ⊢[PRAAx] truncated m (succ k) * pw (succ k) (monus m (succ k)) ≐
      truncated m k * pw (succ (succ k)) (monus m (succ k)) := by
  ipra_cases (lt_or_le k m) as [hi,lo]
  · unfold truncated
    ipra_rw [Common.monus_monus_of_le hi, Common.monus_monus_of_le (le_of_lt hi),
      Common.monus_succ_of_lt hi, fact_succ k, pw_succ (succ k)]
    ipra_ring
  · have cap := le_trans lo (le_succ_self k)
    have hz : le m k :: Γ ⊢[PRAAx] monus m (succ k) ≐ zero := cap
    ipra_rw [truncated_full cap, truncated_full lo, hz, pw_zero, pw_zero]

def factorials (f : PTm 2) := ap2 factF f zero
def tailBody (f : PTm 2) : PTm 2 := monus (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))
def cappedBody (f : PTm 2) : PTm 2 := truncated (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

def excess (f : PTm 2) (N x k : PTm n) := ap2 (sumF (tailBody f)) N (pairT k x)
def capped (f : PTm 2) (N x k : PTm n) := ap2 (prodF (cappedBody f)) N (pairT k x)

ipra_subst excess
ipra_subst capped

theorem tail_at (f : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (tailBody f) i (pairT k x) ≐ monus (inst2 f i x) k := by
  ipra_eval [tailBody]
  exact congrMonus (congrInst2 f (.eqRefl i) (snd_pair k x)) (.eqRefl k)

theorem capped_at (f : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (cappedBody f) i (pairT k x) ≐ truncated (inst2 f i x) k := by
  ipra_eval [cappedBody, subst_truncated]
  change Γ ⊢[PRAAx] truncated (inst2 f i (sndT (pairT k x))) k ≐ _
  ipra_rw [snd_pair k x]

theorem capped_zero (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] capped f N x zero ≐ one := by
  refine Prf.eqTrans ?_ (prod_one N x)
  unfold capped
  ipra_prod_congr [_hi]
  simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
  exact (capped_at _ _ _ _).eqTrans (truncated_zero _)

theorem capped_full (f : PTm 2) (N x k : PTm n)
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift k))) :
    Γ ⊢[PRAAx] capped f N x k ≐ ap2 (prodF (factorials f)) N x := by
  unfold capped
  ipra_prod_congr [hi]
  refine (capped_at _ _ _ _).eqTrans ((truncated_full (cap.allOpen.wk.impE hi)).eqTrans ?_)
  simp only [factorials, inst2, subst_ap2, PTm.subst_zero]
  exact .eqRefl _

private theorem append {a b c d i j p q : PTm n}
    (pre : Γ ⊢[PRAAx] a * pw p i ≐ b * pw q i)
    (last : Γ ⊢[PRAAx] c * pw p j ≐ d * pw q j) :
    Γ ⊢[PRAAx] a * c * pw p (i+j) ≐ b * d * pw q (i+j) := by
  ipra_rw [pw_add p, pw_add q]
  refine Prf.eqTrans ?_ ((congrMul pre last).eqTrans ?_) <;> ipra_ring

theorem capped_step (f : PTm 2) (N x k : PTm n) :
    Γ ⊢[PRAAx] capped f N x (succ k) * pw (succ k) (excess f N x (succ k)) ≐
      capped f N x k * pw (succ (succ k)) (excess f N x (succ k)) := by
  unfold capped excess
  ipra_induct_upto N
  · ipra_rw* [prod_zero, sum_zero, pw_zero]
  · ipra_step [ih,_hi]
    ipra_rw* [prod_succ', sum_succ', capped_at, tail_at]
    exact append ih (truncated_step _ _)

private theorem advance {a b c d i j : PTm n}
    (pre : Γ ⊢[PRAAx] le a b) (cap : Γ ⊢[PRAAx] le i j)
    (left : Γ ⊢[PRAAx] c * pw (succ k) i ≐ a * pw (succ (succ k)) i)
    (right : Γ ⊢[PRAAx] d * pw (succ k) j ≐ b * pw (succ (succ k)) j) :
    Γ ⊢[PRAAx] le c d := by
  let p := succ k
  have h := Common.mul_le_mul pre (ratio_power (le_succ_self p) cap)
  apply Common.mul_cancel_le (Common.one_le_mul _ _
    (pw_one_le (Common.one_le_succ k) i) (pw_one_le (Common.one_le_succ k) j))
  refine le_congr ?_ ?_ h
  · refine Prf.eqTrans ?_ ((congrMul left.eqSymm (.eqRefl (pw p j))).eqTrans ?_) <;> ipra_ring
  · refine Prf.eqTrans ?_ ((congrMul right.eqSymm (.eqRefl (pw p i))).eqTrans ?_) <;> ipra_ring

theorem compare_capped (f g : PTm 2) (N x M y K : PTm n)
    (major : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      le (excess f (Syn.shift N) (Syn.shift x) (succ (var 0)))
        (excess g (Syn.shift M) (Syn.shift y) (succ (var 0))))) :
    Γ ⊢[PRAAx] le (capped f N x K) (capped g M y K) := by
  ipra_induct_upto K
  · exact le_congr (capped_zero _ _ _).eqSymm (capped_zero _ _ _).eqSymm (le_refl _)
  · ipra_step [ih,hi]
    exact advance ih (major.allOpen.wk2.impE hi) (capped_step _ _ _ _) (capped_step _ _ _ _)

/-- Pointwise domination of the excess sums at every positive threshold
up to a common bound implies domination of the products of factorials. -/
theorem compare (f g : PTm 2) (N x M y K : PTm n)
    (capF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift K)))
    (capG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 g (var 0) (Syn.shift y)) (Syn.shift K)))
    (major : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      le (excess f (Syn.shift N) (Syn.shift x) (succ (var 0)))
        (excess g (Syn.shift M) (Syn.shift y) (succ (var 0))))) :
    Γ ⊢[PRAAx] le (ap2 (prodF (factorials f)) N x) (ap2 (prodF (factorials g)) M y) :=
  le_congr (capped_full _ _ _ _ capF) (capped_full _ _ _ _ capG) (compare_capped _ _ _ _ _ _ _ major)

#print axioms subst_truncated
#print axioms truncated_zero
#print axioms truncated_full
#print axioms truncated_step
#print axioms subst_excess
#print axioms subst_capped
#print axioms tail_at
#print axioms capped_at
#print axioms capped_zero
#print axioms capped_full
#print axioms append
#print axioms capped_step
#print axioms advance
#print axioms compare_capped
#print axioms compare

end LeanProofs.IPRA.Combinatorics.FactorialMajorization
