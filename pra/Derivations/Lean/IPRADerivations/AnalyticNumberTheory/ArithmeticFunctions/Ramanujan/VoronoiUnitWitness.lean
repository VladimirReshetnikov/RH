import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorNonvanishing
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSumDivisibility
import IPRADerivations.Core.InductTactics

/-! # A unit residue with nonzero floor difference

At the first prime power not dividing X the adjugate detects a
nonzero term. Remove the integral coefficient from that term and
recover a witness among the unit residues below N. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (exists_not_dvd_of_sum)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (signedEntry)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_ofNat subst_zabs)
open NewtonUnitMatrix (matrix action actionBody actionData subst_actionData action_at masked twistFactor)
open Primes (prime)
open ValuationCongruence (cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e m p s : PTm n}

private theorem strip_factor {r b z : ZT n} (eq : Γ ⊢[PRAAx] ZT.eq z (r*b))
    (hn : Γ ⊢[PRAAx] neg (dvd m (zabs z))) :
    Γ ⊢[PRAAx] neg (dvd m (zabs b)) := by
  have h := (zabs_congr (ZT.toZ_eq eq)).eqTrans ((LeanProofs.IPRA.IntOrder.zabs_mul r b).eqTrans (mul_comm _ _))
  exact .impI (hn.wk.impE (dvd_congr h.wk.eqSymm (dvd_mul_all _ Prf.hyp0)))

private theorem selected_unit (c p : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] lt s N)
    (bad : Γ ⊢[PRAAx] neg (dvd m (zabs ((actionBody diffRows).val s
      (actionData N e one (unitData N m c e p)))))) :
    Γ ⊢[PRAAx] (gcd s N ≐ one) ⋏ neg (dvd m (zabs (floorDifference N m c e s p))) := by
  have term := action_at (Γ := Γ) diffRows N e one (unitData N m c e p) s
  have keep : Γ ⊢[PRAAx] gcd s N ≐ one := by
    ipra_cases (eq_or_ne (gcd s N) one) as [us,off] with [term,bad]
    · exact us
    · refine .botE _ (bad.impE (dvd_congr (Prf.eqTrans (zabs_ofNat zero).eqSymm ?_) (rem_zero m)))
      refine Prf.eqSymm (zabs_congr ?_)
      ipra_lc [masked] ZT.toZ_eq term +
        ZT.toZ _ (signedEntry (matrix N e) N one s) *
          ZT.toZ _ (diffRows.val (rem (s*one) N) (unitData N m c e p)) * natEq (eqb_of_ne off)
  refine .andI keep ?_
  have h := (rem_of_eq (Common.mul_one_right s)).eqTrans (Euler.rem_small hn hs)
  have v := ZB.toZ_val_congr diffRows h (.eqRefl (unitData N m c e p))
  have d := zabs_congr (v.trans (ZT.toZ_eq (diff_row N m c e p s)))
  exact .impI ((strip_factor term bad).wk.impE (dvd_congr d.wk.eqSymm Prf.hyp0))

theorem unit_witness (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let c := primitiveMultiplier N p
    let m := cutoff p (twistFactor N e)
    Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift N) ≐ one) ⋏
      neg (dvd (Syn.shift m) (zabs (floorDifference (Syn.shift N) (Syn.shift m)
        (Syn.shift c) (Syn.shift e) (var 0) (Syn.shift p))))) := by
  intro c m
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le (le_trans Common.one_le_two hp.andE₁) _
  have raw : Γ ⊢[PRAAx] neg (dvd m (zabs (action diffRows N e one (unitData N m c e p)))) :=
    strip_factor (r := ZT.ofNat (cofactor N e)) (ZT.derive rfl) (floor_nonzero large he hp big)
  have hit := exists_not_dvd_of_sum (actionBody diffRows) m N
    (actionData N e one (unitData N m c e p)) hm raw
  refine .exE hit (.exOpen (.andI Prf.hyp0.andE₁ ?_))
  have bound := hn.shift
  simp only [Fm.shift,subst_le,PTm.subst_succ,PTm.subst_zero] at bound
  simp only [Syn.shift,subst_actionData,subst_unitData,one,PTm.subst_succ,PTm.subst_zero]
  exact selected_unit _ _ bound.wk Prf.hyp0.andE₁ Prf.hyp0.andE₂

#print axioms unit_witness

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
