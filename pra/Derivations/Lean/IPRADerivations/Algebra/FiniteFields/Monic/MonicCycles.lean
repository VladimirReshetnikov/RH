import IPRADerivations.Algebra.FiniteFields.Monic.MonicCompare

/-! # Descent of a Frobenius cycle of arbitrary length

The orbit product descends as soon as the last conjugate returns
to the starting point. Its length need not be the field degree. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H u e i : PTm n}

theorem rotate_at (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (he : Γ ⊢[PRAAx] le one e) (ret : Γ ⊢[PRAAx] conjugate p d H u e ≐ u) :
    Γ ⊢[PRAAx] orbit p d H (power p d H u p) e ≐ orbit p d H u e := by
  have prev := (Common.pos_of_one_le he).eqSymm
  have c := conjugate_next h hu (pred e)
  ipra_rw [prev] at c using [subst_conjugate]
  have a := orbit_head h hu (pred e)
  have b := push_factor (Γ := Γ) p d H (power p d H u p) (pred e)
  ipra_rw [prev] at a using [subst_orbit]
  ipra_rw [prev,c.eqSymm.eqTrans ret] at b using [subst_orbit,subst_adjoin,subst_opposite]
  exact b.eqTrans a.eqSymm

theorem digit_lt (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (he : Γ ⊢[PRAAx] le one e) (ret : Γ ⊢[PRAAx] conjugate p d H u e ≐ u) (i : PTm n) :
    Γ ⊢[PRAAx] lt (lower p d (orbit p d H u e) i) p := by
  have fix := (twist_orbit h hu e).eqTrans (rotate_at h hu he ret)
  refine constant_of_fixed h (lower_lt h _ _) ((twist_all h (orbit_small h u e) i).eqSymm.eqTrans ?_)
  ipra_rw [fix] using [subst_lower]

private def digit : PTm 2 :=
  let data := fstT (var 1)
  let p := fstT data
  let d := fstT (sndT data)
  let H := fstT (sndT (sndT data))
  let u := sndT (sndT (sndT data))
  let e := sndT (var 1)
  lower p d (orbit p d H u e) (monus e (succ (var 0)))

def cycleWord (p d H u e : PTm n) := packed digit e (pairT (args p d H u) e) p
ipra_subst cycleWord [subst_packed,subst_args]

private theorem digit_read (p d H u e i : PTm n) :
    Γ ⊢[PRAAx] inst2 digit i (pairT (args p d H u) e) ≐
      lower p d (orbit p d H u e) (monus e (succ i)) := by
  unfold args
  ipra_eval [digit,subst_lower,subst_orbit]

private theorem digit_ok (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (he : Γ ⊢[PRAAx] le one e) (ret : Γ ⊢[PRAAx] conjugate p d H u e ≐ u) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift e) ⟶
      lt (inst2 digit (var 0) (Syn.shift (pairT (args p d H u) e))) (Syn.shift p)) := by
  ipra_enter [_hi] with [h,hu,he,ret] using [subst_args,subst_valid,subst_conjugate]
  exact lt_congr (digit_read _ _ _ _ _ _).eqSymm (.eqRefl _) (digit_lt h hu he ret _)

theorem cycle_lt (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (he : Γ ⊢[PRAAx] le one e) (ret : Γ ⊢[PRAAx] conjugate p d H u e ≐ u) :
    Γ ⊢[PRAAx] lt (cycleWord p d H u e) (pw p e) :=
  packed_lt _ _ _ _ (digit_ok h hu he ret)

theorem read_cycle (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (he : Γ ⊢[PRAAx] le one e) (ret : Γ ⊢[PRAAx] conjugate p d H u e ≐ u)
    (hi : Γ ⊢[PRAAx] lt i e) :
    Γ ⊢[PRAAx] coef p (cycleWord p d H u e) (monus e (succ i)) ≐ lower p d (orbit p d H u e) i := by
  refine (packed_digit _ _ _ _ _ (digit_ok h hu he ret) (Common.monus_succ_lt e i hi)).eqTrans
    ((digit_read _ _ _ _ _ _).eqTrans ?_)
  ipra_rw [(Common.monus_succ_of_lt hi).eqSymm,Common.monus_monus_of_le (le_of_lt hi)] using [subst_lower]

#print axioms cycle_lt
#print axioms read_cycle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
