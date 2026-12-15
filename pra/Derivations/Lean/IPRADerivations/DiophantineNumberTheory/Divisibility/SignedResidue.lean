import IPRADerivations.Core.LogicTactics
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum
import IPRADerivations.Core.LinearCombination

/-! # Residues of scaled signed integers

Compute a natural representative by replacing the minus sign by q−1.
The signed correction records the exact discarded multiple, and
congruence is preserved by scaling, composition and finite sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_congr zabs_scale subst_zabs)
open Coprime (dvd_mul' dvd_trans' dvd_of_eq' dvd_sub')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedWeight (q c : PTm n) (z : ZT n) := c*(z.pos+monus q one*z.neg)
ipra_subst signedWeight

theorem weight_divisible (q c : PTm n) (z : ZT n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] dvd q (signedWeight q c z)) :
    Γ ⊢[PRAAx] dvd q (c*zabs z) := by
  have pos := Common.pos_of_one_le hq
  have other := dvd_of_eq' pos (.eqRefl (q*(c*z.neg)))
  have eq := eq_add_of_le hq
  unfold signedWeight at h
  change Γ ⊢[PRAAx] dvd q (c*(monus z.pos z.neg+monus z.neg z.pos))
  ipra_cases (le_total z.pos z.neg) as [minus,plus] with [h,other,pos,eq]
  · refine dvd_sub' pos (dvd_congr ?_ other) h
    ipra_lc 𝔞 (c*z.neg)*natEq eq + 𝔞 c*natEq (eq_add_of_le minus) - 𝔞 c*natEq minus
  · refine dvd_sub' pos (dvd_congr ?_ h) other
    ipra_lc -𝔞 (c*z.neg)*natEq eq + 𝔞 c*natEq (eq_add_of_le plus) - 𝔞 c*natEq plus

#print axioms weight_divisible

def signedCorrection (q c : PTm n) (a : ZT n) : ZT n :=
  ⟨c*a.neg,quo (signedWeight q c a) q⟩

theorem signed_correction (q c z : PTm n) (a : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] z ≐ rem (signedWeight q c a) q) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat z - ZT.ofNat c*a) (ZT.ofNat q * signedCorrection q c a) := by
  have split := natEq (eq_add_of_le hq)
  have div := natEq (div_mod_at (x := signedWeight q c a) (Common.pos_of_one_le hq)).andE₁
  have read := natEq hz
  apply ZT.derive
  simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ,signedCorrection,signedWeight,Q.mk_mul,Q.mk_add,Q.mk_one,map_mul,map_add,map_one]
    at split div read ⊢
  linear_combination read - div - Groth.ι (Q.mk Γ c)*Groth.ι (Q.mk Γ a.neg)*split

theorem signed_difference (q c z : PTm n) (a : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] z ≐ rem (signedWeight q c a) q) :
    Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*a)) :=
  dvd_of_eq' (Common.pos_of_one_le hq)
    ((zabs_congr (ZT.toZ_eq (signed_correction q c z a hq hz))).eqTrans (zabs_scale _ _))

#print axioms signed_correction
#print axioms signed_difference

theorem signed_dvd_mul (q : PTm n) (a b : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] dvd q (zabs b)) : Γ ⊢[PRAAx] dvd q (zabs (a*b)) :=
  dvd_congr (Foundations.GapDecision.zabs_mul _ _).eqSymm
    (dvd_congr (mul_comm _ _) (dvd_mul' (Common.pos_of_one_le hq) (zabs a) h))

#print axioms signed_dvd_mul

theorem compose_signed_difference (q c z : PTm n) (a b : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (left : Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*a)))
    (right : Γ ⊢[PRAAx] dvd q (zabs (a-b))) :
    Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*b)) := by
  have e : ZT.toZ Γ ((ZT.ofNat z - ZT.ofNat c*a) + ZT.ofNat c*(a-b)) =
      ZT.toZ Γ (ZT.ofNat z - ZT.ofNat c*b) := by
    simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul]
    ring
  exact dvd_congr (zabs_congr e) (dvd_zabs_add (Common.pos_of_one_le hq) left
    (signed_dvd_mul _ _ _ hq right))

#print axioms compose_signed_difference

theorem extra_signed_difference (p H c z : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : let q := pw p (succ (succ H))
      Γ ⊢[PRAAx] z ≐ rem (signedWeight q c a) q) :
    Γ ⊢[PRAAx] dvd (pw p (succ H)) (zabs (ZT.ofNat z - ZT.ofNat c*a)) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have lo := Common.pos_of_one_le (pw_one_le pos (succ H))
  have hi := pw_one_le pos (succ (succ H))
  exact dvd_trans' lo (Common.pos_of_one_le hi) (dvd_of_eq' lo (pw_succ p (succ H)))
    (signed_difference _ _ _ _ hi h)

theorem signed_live (q c z : PTm n) (a : ZT n)
    (hq : Γ ⊢[PRAAx] le one q)
    (diff : Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*a)))
    (live : Γ ⊢[PRAAx] neg (rem z q ≐ zero)) :
    Γ ⊢[PRAAx] neg (dvd q (c*zabs a)) := by
  refine .impI (live.wk.impE ?_)
  have e := dvd_zabs_add (Common.pos_of_one_le hq).wk diff.wk
    (dvd_congr (zabs_scale c a).eqSymm Prf.hyp0)
  have cancel : ZT.toZ (dvd q (c*zabs a) :: Γ) (ZT.ofNat z - ZT.ofNat c*a + ZT.ofNat c*a) =
      ZT.toZ (dvd q (c*zabs a) :: Γ) (ZT.ofNat z) := by
    rw [ZT.toZ_add,ZT.toZ_sub,sub_add_cancel]
  exact dvd_congr ((zabs_congr cancel).eqTrans (zabs_ofNat z)) e

#print axioms extra_signed_difference
#print axioms signed_live

theorem signed_sum_congruence (f g : ZB) (q N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (Syn.shift q) (zabs (f.val (var 0) (Syn.shift x) - g.val (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] dvd q (zabs (f.sum N x - g.sum N y)) := by
  ipra_induct_upto N using [dvd,subst_zabs,ZB.subst_sum]
  · have z : ZT.toZ Γ (f.sum zero x - g.sum zero y) = ZT.toZ Γ (ZT.ofNat zero) := by
      simp only [ZT.toZ_sub,ZB.toZ_sum_zero,ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_self]
    exact dvd_congr ((zabs_congr z).eqTrans (zabs_ofNat _)).eqSymm (rem_zero _)
  · ipra_step [ih,hi] with [hq] using [dvd,subst_zabs,ZB.subst_sum]
    ipra_scope i sh Δ shifting [q,x,y]
    have e : ZT.toZ Δ ((f.sum i x' - g.sum i y') + (f.val i x' - g.val i y')) =
        ZT.toZ Δ (f.sum (succ i) x' - g.sum (succ i) y') := by
      simp only [ZT.toZ_add,ZT.toZ_sub,ZB.toZ_sum_succ]
      ring
    exact dvd_congr (zabs_congr e)
      (dvd_zabs_add (Common.pos_of_one_le hq) ih (h.allOpen.wk2.impE hi))

#print axioms signed_sum_congruence

end LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
