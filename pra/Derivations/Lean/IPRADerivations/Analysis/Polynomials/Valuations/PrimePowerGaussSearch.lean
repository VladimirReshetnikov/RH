import IPRADerivations.Analysis.Polynomials.Valuations.PrimePowerGaussBlocks
import IPRADerivations.Core.SubstCommand

/-!
# Finding a prime-power radius with a short Newton segment

An explicit search succeeds below L·2^(6CB+1). Neither the degree of the
polynomial nor any denominator of a coefficient valuation occurs in the
cutoff. The output controls even the last minimizing index, so it can
also be used to choose a small interpolation grid.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (lt_pw)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L m x p C B h : PTm n} {f : PTm 2}

def cost (f : PTm 2) (m x p C h : PTm n) :=
  C*(h+two)*gaussMaxIdx f m x one (denom p h)
ipra_subst cost [subst_gaussMaxIdx,subst_denom]

private def test (f : PTm 2) (m x p C L h : PTm n) :=
  monus L h + monus (succ (cost f m x p C h)) (denom p h)
ipra_subst test [subst_cost,subst_denom]

private def data (m x p C L : PTm n) := pairT (pairT m x) (pairT p (pairT C L))

private def check (f : PTm 2) : PTm 2 :=
  let z := var (n := 2) 1
  test f (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z))
    (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) (var 0)

private theorem check_at (f : PTm 2) (m x p C L h : PTm n) :
    Γ ⊢[PRAAx] inst2 (check f) h (data m x p C L) ≐ test f m x p C L h := by
  ipra_eval [check,data,subst_test]

/-- Least admissible h, corresponding to primitive roots of order p^(h+1). -/
def level (f : PTm 2) (m x p C L B : PTm n) :=
  Search.mu (check f) (limit L C B) (data m x p C L)
ipra_subst level [Search.mu,data,subst_limit]

private theorem earlier (hlo : Γ ⊢[PRAAx] le L h)
    (hi : Γ ⊢[PRAAx] lt h (level f m x p C L B)) :
    Γ ⊢[PRAAx] le (denom p h) (cost f m x p C h) := by
  ipra_cases (lt_or_le (cost f m x p C h) (denom p h)) as [bad,ok] with [hi,hlo]
  · have hit := (check_at f m x p C L h).eqTrans
      ((congrAdd hlo bad).eqTrans (add_zero zero))
    exact ((Search.search_minimal (f := check f) hi).impE hit).botE _
  · exact ok

theorem level_lt (hp : Γ ⊢[PRAAx] le two p)
    (hC : Γ ⊢[PRAAx] le one C) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] valLE (gaussVal f m x one (denom p L)) (valFin B one)) :
    Γ ⊢[PRAAx] lt (level f m x p C L B) (limit L C B) := by
  ipra_cases (lt_or_le (level f m x p C L B) (limit L C B)) as [ok,no] with [hp,hC,hL,cap]
  · exact ok
  · refine (not_costly hp hC hL cap ?_).botE _
    ipra_enter [lo,hi] with [no] using [costly,subst_level,subst_limit,subst_gaussMaxIdx,subst_denom]
    exact earlier lo (lt_of_lt_of_le hi no)

theorem level_spec (hp : Γ ⊢[PRAAx] le two p)
    (hC : Γ ⊢[PRAAx] le one C) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] valLE (gaussVal f m x one (denom p L)) (valFin B one)) :
    let i := level f m x p C L B
    Γ ⊢[PRAAx] le L i ⋏ lt i (limit L C B) ⋏
      lt (C*(i+two)*gaussMaxIdx f m x one (denom p i)) (denom p i) := by
  have small := level_lt hp hC hL cap
  have spec := Search.search_spec (Γ := Γ) (f := check f) (limit L C B) zero (data m x p C L)
  have e := (check_at _ _ _ _ _ _ _).eqSymm.eqTrans (spec.andE₂.andE₁.impE small)
  exact .andI (Common.add_eq_zero_left e) (.andI small (Common.add_eq_zero_right e))

theorem segment_bound (hp : Γ ⊢[PRAAx] le two p)
    (hC : Γ ⊢[PRAAx] le one C) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] valLE (gaussVal f m x one (denom p L)) (valFin B one)) :
    let i := level f m x p C L B
    Γ ⊢[PRAAx] lt (C*(i+two)*gaussSegLen f m x one (denom p i)) (denom p i) :=
  lt_of_le_of_lt (mul_le_mul_left _ (Common.monus_le_self _ _))
    (level_spec hp hC hL cap).andE₂.andE₂

/-- A bound at any positive slope with denominator L suffices. -/
theorem cap_of_slope {r : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] valLE (gaussVal f m x r L) (valFin B one)) :
    Γ ⊢[PRAAx] valLE (gaussVal f m x one (denom p L)) (valFin B one) := by
  refine valLE_trans (gaussVal_mono_slope f m x one _ r L (denom_pos L hp) hL ?_) cap
  have q := Common.pos_of_two_le hp
  have h : Γ ⊢[PRAAx] le one (pred p) := by ipra_le sl hp with natEq q
  unfold denom
  ipra_le sl (le_of_lt (lt_pw hp L)) + 𝔞 (pw p L)*sl (Common.one_le_mul _ _ hr h)

#print axioms level_spec
#print axioms segment_bound
#print axioms cap_of_slope

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss
