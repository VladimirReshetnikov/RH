import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicDisplacement

/-! # Separate any two distinct frequencies on a dyadic grid

A single displacement, calculated from the residues alone, makes
the two increments differ by half a period. The inputs need not
be in the first period. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g h t : PTm n}

def gap (M f g : PTm n) := rem (f+rem (monus M one*g) M) M
def separate (h t f g : PTm n) := displacement h (gap (h+h) f g) t

ipra_subst gap [rem,PTm.subst_monus]
ipra_subst separate [subst_gap,subst_displacement]

theorem separate_spec (hh : Γ ⊢[PRAAx] le one h)
    (cover : Γ ⊢[PRAAx] dvd (h+h) (pw two t))
    (diff : Γ ⊢[PRAAx] neg (rem f (h+h) ≐ rem g (h+h))) :
    let a := separate h t f g
    Γ ⊢[PRAAx] rem (a*g+h) (h+h) ≐ rem (a*f) (h+h) := by
  intro a
  let i := gap (h+h) f g
  have hm := le_trans hh (le_add_right h h)
  have pos := Common.pos_of_one_le hm
  have e := difference_balance (h+h) f g i hm (.eqRefl _)
  have ne : Γ ⊢[PRAAx] neg (i ≐ zero) := by
    refine .impI (diff.wk.impE (e.wk.eqSymm.eqTrans (congrAp2 remF ?_ (.eqRefl _))))
    exact (congrAdd (.eqRefl g) Prf.hyp0).eqTrans (add_zero _)
  have hi : Γ ⊢[PRAAx] lt i (h+h) := (div_mod_at pos).andE₂
  have half : Γ ⊢[PRAAx] rem (a*i) (h+h) ≐ h := displacement_spec hh hi ne cover
  have small : Γ ⊢[PRAAx] lt h (h+h) := by ipra_le sl hh
  have lift := (Division.div_mod_of_lt pos small).andE₂.eqTrans half.eqSymm
  have mul : Γ ⊢[PRAAx] a*g+a*i ≐ a*(g+i) := by ipra_ring
  exact (rem_add_congr pos (.eqRefl _) lift).eqTrans
    ((congrAp2 remF mul (.eqRefl _)).eqTrans (rem_mul_congr2 pos (.eqRefl _) e))

theorem dyadic_cover (k : PTm n) :
    let h := pw two k
    Γ ⊢[PRAAx] dvd (h+h) (pw two (succ k)) := by
  intro h
  have pos := Common.pos_of_one_le (Γ := Γ) (le_trans (pw_one_le Common.one_le_two k) (le_add_right h h))
  exact dvd_of_eq' pos (w := one) ((pw_succ _ _).eqTrans (by unfold h; ipra_ring))

theorem dyadic_separation {k : PTm n}
    (diff : Γ ⊢[PRAAx] neg (rem f (pw two k+pw two k) ≐ rem g (pw two k+pw two k))) :
    let h := pw two k
    let a := separate h (succ k) f g
    Γ ⊢[PRAAx] rem (a*g+h) (h+h) ≐ rem (a*f) (h+h) :=
  separate_spec (pw_one_le Common.one_le_two k) (dyadic_cover k) diff

#print axioms separate_spec
#print axioms dyadic_separation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency
