import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicFixed

/-! Convert the monic product to a prime-field word. In the
target format digit j is the coefficient of X^j, reversing
the order of the stored lower coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def digitBody : PTm 2 :=
  let p := fstT (var 1)
  let d := fstT (sndT (var 1))
  let H := fstT (sndT (sndT (var 1)))
  let u := sndT (sndT (sndT (var 1)))
  lower p d (orbit p d H u d) (monus d (succ (var 0)))

def encode (p d H u : PTm n) := packed digitBody d (args p d H u) p
ipra_subst encode [subst_packed]

private theorem digit_at (p d H u i : PTm n) :
    Γ ⊢[PRAAx] inst2 digitBody i (args p d H u) ≐
      lower p d (orbit p d H u d) (monus d (succ i)) := by
  unfold args
  ipra_eval [digitBody,subst_lower,subst_orbit]

variable {p d H u i : PTm n}

private theorem digit_bound (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 digitBody (var 0) (Syn.shift (args p d H u))) (Syn.shift p)) := by
  ipra_enter [hi] with [h,hu] using [subst_args,subst_valid]
  exact lt_congr (digit_at _ _ _ _ _).eqSymm (.eqRefl _) (fixed_coeff h hu _)

theorem encode_lt (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] lt (encode p d H u) (pw p d) :=
  packed_lt _ _ _ _ (digit_bound h hu)

theorem read_encode (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] coef p (encode p d H u) (monus d (succ i)) ≐ lower p d (orbit p d H u d) i := by
  refine (packed_digit _ _ _ _ _ (digit_bound h hu) (Common.monus_succ_lt d i hi)).eqTrans
    ((digit_at _ _ _ _ _).eqTrans ?_)
  ipra_rw [(Common.monus_succ_of_lt hi).eqSymm,Common.monus_monus_of_le (le_of_lt hi)]
    using [subst_lower]

#print axioms encode_lt
#print axioms read_encode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
