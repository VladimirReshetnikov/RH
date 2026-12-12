import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDual

/-! Compare two affine functions in one residue field. After
adding the same offset to both sides the equation has the
form (x−y)j = b−a. Encode subtraction with multiplier p−1. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (rem_cancel)
open SpreadClassMass (residue_cases unitPhase unit_hit unit_miss phase_res)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def delta (p x y : PTm n) := rem (x + pred p * y) p

ipra_subst delta [rem,subst_ap2]

theorem restore (p x y : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (y + delta p x y) p ≐ rem x p := by
  have pos := Common.pos_of_two_le hp
  refine (rem_add_congr pos (.eqRefl _) (rem_rem' _ pos)).eqTrans ?_
  refine Prf.eqTrans (congrAp2 remF ?_ (.eqRefl _)) (rem_add_mul' (q := y) pos)
  have e := congrAdd (Prf.eqRefl (Γ := Γ) x) (congrMul pos.eqSymm (.eqRefl y))
  refine Prf.eqTrans ?_ e
  ipra_ring

theorem unit_delta (p x y : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hx : Γ ⊢[PRAAx] lt x p) (hy : Γ ⊢[PRAAx] lt y p) (ne : Γ ⊢[PRAAx] neg (x ≐ y)) :
    Γ ⊢[PRAAx] gcd (delta p x y) p ≐ one := by
  have hp := pr.andE₁
  ipra_cases (residue_cases pr (Euler.rem_lt hp (x + pred p * y))) as [zeroD,unit] with [hp,hx,hy,ne]
  · have h := (restore p x y hp).eqSymm
    have e := (congrAdd (.eqRefl y) zeroD).eqTrans (add_zero y)
    exact .botE _ (ne.impE ((Euler.rem_small hp hx).eqSymm.eqTrans
      (h.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans (Euler.rem_small hp hy)))))
  · exact unit

theorem shift_slope (p a x y j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem ((a + y*j) + delta p x y*j) p ≐ rem (a + x*j) p := by
  have pos := Common.pos_of_two_le hp
  refine (congrAp2 remF (add_assoc _ _ _) (.eqRefl _)).eqTrans ?_
  refine rem_add_congr pos (.eqRefl _) ?_
  exact (congrAp2 remF (add_mul _ _ _).eqSymm (.eqRefl _)).eqTrans
    (rem_mul_congr pos (restore _ _ _ hp) (.eqRefl _))

theorem shift_offset (p a b t : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem ((a+t) + delta p b a) p ≐ rem (b+t) p := by
  have e : Γ ⊢[PRAAx] (a+t) + delta p b a ≐ (a + delta p b a) + t := by ipra_ring
  exact (congrAp2 remF e (.eqRefl _)).eqTrans
    (rem_add_congr (Common.pos_of_two_le hp) (restore _ _ _ hp) (.eqRefl _))

#print axioms restore
#print axioms unit_delta
#print axioms shift_slope
#print axioms shift_offset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
