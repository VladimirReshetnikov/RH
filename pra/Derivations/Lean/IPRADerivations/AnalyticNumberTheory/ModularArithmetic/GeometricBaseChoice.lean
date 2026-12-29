import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricPowerSeparation

/-! # Choosing a base whose geometric sum avoids every power of ℓ

The chosen base must itself differ from ℓ. If the other base is ℓ,
the prescribed residue already excludes every power of ℓ. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y D r s ℓ : PTm n}

def suitable (q r ℓ : PTm n) := neg (q ≐ ℓ) ⋏ avoidsPowers ℓ (series q r)

ipra_subst suitable [subst_avoidsPowers,subst_series]

theorem unit_excludes_power (hr : Γ ⊢[PRAAx] le two r) (hd : Γ ⊢[PRAAx] lt r D)
    (hx : Γ ⊢[PRAAx] rem x D ≐ r) (hp : Γ ⊢[PRAAx] rem ℓ D ≐ one) :
    Γ ⊢[PRAAx] avoidsPowers ℓ x := by
  have h := lt_of_le_of_lt (le_trans Common.one_le_two hr) hd
  have pos := Common.pos_of_two_le h
  have e := hp.eqTrans (rem_of_lt pos h).eqSymm
  have u := (Order.pw_rem_congr pos e (val ℓ x)).eqTrans
    ((congrAp2 remF (Order.pw_one_base _) (.eqRefl _)).eqTrans (rem_of_lt pos h))
  exact .impI ((Common.ne_of_lt hr.wk).impE (u.wk.eqSymm.eqTrans
    ((congrAp2 remF .hyp0 (.eqRefl _)).eqSymm.eqTrans hx.wk)))

theorem choose_base (hr : Γ ⊢[PRAAx] le two r) (odd : Γ ⊢[PRAAx] rem r two ≐ one)
    (small : Γ ⊢[PRAAx] lt (succ r) (pw two s)) (hp : Γ ⊢[PRAAx] le two ℓ)
    (less : Γ ⊢[PRAAx] lt x y) (hy : Γ ⊢[PRAAx] le two y)
    (high : Γ ⊢[PRAAx] le (pw y r) (pw two (pw two s)))
    (rx : Γ ⊢[PRAAx] rem x (pw two (two*s+s)) ≐ one)
    (ry : Γ ⊢[PRAAx] rem y (pw two (two*s+s)) ≐ one) :
    Γ ⊢[PRAAx] suitable x r ℓ ⋎ suitable y r ℓ := by
  have hd := lt_of_lt_of_le (lt_of_le_of_lt (le_succ_self r) small)
    (pw_le_pw_exp Common.one_le_two (le_add_left s (two*s)))
  have a := series_residue hr hd rx
  have b := series_residue hr hd ry
  ipra_cases (eq_or_ne x ℓ) as [left,nx] with [hr,odd,small,hp,less,hy,high,rx,ry,hd,a,b]
  · have ne : _ ⊢[PRAAx] neg (y ≐ ℓ) :=
      .impI ((Common.ne_of_lt less.wk).impE (left.wk.eqTrans Prf.hyp0.eqSymm))
    exact .orI₂ (.andI ne (unit_excludes_power hr hd b ((congrAp2 remF left.eqSymm (.eqRefl _)).eqTrans rx)))
  ipra_cases (eq_or_ne y ℓ) as [right,ny] with [hr,odd,small,hp,less,hy,high,ry,hd,a,b,nx]
  · exact .orI₁ (.andI nx (unit_excludes_power hr hd a ((congrAp2 remF right.eqSymm (.eqRefl _)).eqTrans ry)))
  have fit := lt_of_lt_of_le (series_below_power r hy) high
  exact .orE (pair_separation hr odd small hp (series_strict hr less) fit a b)
    (.orI₁ (.andI nx.wk .hyp0)) (.orI₂ (.andI ny.wk .hyp0))

#print axioms unit_excludes_power
#print axioms choose_base

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
