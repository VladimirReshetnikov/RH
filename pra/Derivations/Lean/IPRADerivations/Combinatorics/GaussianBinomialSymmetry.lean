import IPRADerivations.Combinatorics.GaussianBinomial

/-! # Complementary indices and the two Gaussian recurrences

The second Pascal recurrence supplies a factor depending only on the
lower index. The ordinary recurrence for multichoose instead supplies
a factor depending only on the number of available types. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Combinatorics.GaussianBinomial

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a i k : PTm n}

theorem qBinom_symm (q : PTm n) (hk : Γ ⊢[PRAAx] le k a) :
    Γ ⊢[PRAAx] qBinom q a k ≐ qBinom q a (monus a k) := by
  refine (qBinom_eq_raw (Q := q) hk).eqTrans
    (Prf.eqTrans (congrAp2 quoF (.eqRefl _) ?_)
      (qBinom_eq_raw (Common.monus_le_self a k)).eqSymm)
  unfold qDen
  ipra_rw [Common.monus_monus_of_le hk] using [subst_qFactorial]
  ipra_ring

/-- This Pascal rule also holds at and beyond the last column. -/
theorem qBinom_opposite (hq : Γ ⊢[PRAAx] le two q) (a i : PTm n) :
    Γ ⊢[PRAAx] qBinom q (succ a) (succ i) ≐
      pw q (succ i) * qBinom q a (succ i) + qBinom q a i := by
  ipra_cases (lt_or_le i a) as [hi, hlate] with [hq]
  · have e := Common.monus_succ_of_lt hi
    have top := qBinom_symm q (Order.succ_le_succ (le_of_lt hi))
    have low := qBinom_symm q (le_of_lt hi)
    ipra_rw [succ_monus_succ,e] at top using [subst_qBinom]
    ipra_rw [e] at low using [subst_qBinom]
    have step := qBinom_recurrence hq a (monus a (succ i))
    ipra_rw [Common.monus_monus_of_le hi] at step
    ipra_rw [top,low,qBinom_symm q hi,step]
    ipra_ring
  · have e : le a i :: Γ ⊢[PRAAx] monus a i ≐ zero := hlate
    ipra_rw [qBinom_recurrence hq a i, qBinom_gt_zero q (Order.lt_succ_of_le hlate),
      e, pw_zero]
    ipra_ring

/-- Gaussian multichoose including the empty alphabet. -/
def multichoose (q t k : PTm n) := qBinom q (t + pred k) k

ipra_subst multichoose [subst_qBinom]

theorem multichoose_zero (hq : Γ ⊢[PRAAx] le two q) (t : PTm n) :
    Γ ⊢[PRAAx] multichoose q t zero ≐ one :=
  qBinom_zero_right hq _

theorem multichoose_empty (q : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] multichoose q zero k ≐ zero := by
  unfold multichoose
  ipra_rw [zero_add] using [subst_qBinom]
  exact qBinom_gt_zero q (Common.pred_lt (Common.pos_of_one_le hk))

theorem multichoose_succ_width (hq : Γ ⊢[PRAAx] le two q) (t k : PTm n) :
    Γ ⊢[PRAAx] multichoose q (succ t) k ≐ qBinom q (t + k) k := by
  unfold multichoose
  ipra_cases (zero_or_succ k) as [hz, hp] with [hq]
  · ipra_rw [hz] using [subst_qBinom]
    exact (qBinom_zero_right hq _).eqTrans (qBinom_zero_right hq _).eqSymm
  · have e := (succ_add (Γ := (k ≐ succ (pred k)) :: Γ) t (pred k)).eqTrans
      ((add_succ _ _).eqSymm.eqTrans (congrAdd (.eqRefl _) hp.eqSymm))
    ipra_rw [e] using [subst_qBinom]

theorem multichoose_step (hq : Γ ⊢[PRAAx] le two q) (t k : PTm n) :
    Γ ⊢[PRAAx] multichoose q (succ t) (succ k) ≐
      multichoose q t (succ k) + pw q t * multichoose q (succ t) k := by
  ipra_rw [multichoose_succ_width hq t k]
  unfold multichoose
  ipra_rw [pred_succ, succ_add, qBinom_recurrence hq (t + k) k, add_monus] using [subst_qBinom]

#print axioms qBinom_opposite
#print axioms multichoose_step

end LeanProofs.IPRA.Combinatorics.GaussianBinomial
