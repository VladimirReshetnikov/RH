import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitTranslation
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # Testing signed coefficients by a vector supported on the units

An integral dot product that fails a divisibility test detects a
coefficient at a unit residue that fails the same test. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul dvd_signed_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_right (a : ZT n) {b : ZT n} {m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] ZT.eq b (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] dvd m (zabs (a*b)) := by
  have hz : Γ ⊢[PRAAx] ZT.eq (a*b) (ZT.ofNat zero) := by
    ipra_zlc ZT.toZ Γ a * h
  exact dvd_congr ((zabs_congr (ZT.toZ_eq hz)).eqTrans (zabs_ofNat zero)).eqSymm
    (dvd_congr_left (Common.pos_of_one_le hm).eqSymm (dvd_zero _))

private theorem dvd_term (f g : ZB) (N x y i : PTm n) {m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] (gcd i N ≐ one) ⟶ dvd m (zabs (f.val i x)))
    (off : Γ ⊢[PRAAx] neg (gcd i N ≐ one) ⟶ ZT.eq (g.val i y) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] dvd m (zabs ((ZB.dotBody f g).val i (pairT x y))) := by
  refine dvd_congr (zabs_congr (ZT.toZ_eq (ZB.dot_at (Γ := Γ) f g x y i))).eqSymm ?_
  exact .orE (eq_or_ne (gcd i N) one)
    (dvd_signed_mul _ _ _ hm.wk (h.wk.impE .hyp0))
    (zero_right _ hm.wk (off.wk.impE .hyp0))

theorem dvd_dot (f g : ZB) (N x y : PTm n) {m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (gcd (var 0) (Syn.shift N) ≐ one) ⟶
        dvd (Syn.shift m) (zabs (f.val (var 0) (Syn.shift x)))))
    (supp : Γ ⊢[PRAAx] supported g N y) :
    Γ ⊢[PRAAx] dvd m (zabs (ZB.dot f g N x y)) := by
  unfold supported at supp
  refine dvd_signed_sum (ZB.dotBody f g) m N (pairT x y) hm ?_
  ipra_enter [hi] with [hm] using [subst_pairT]
  exact dvd_term f g _ _ _ _ hm (h.allOpen.wk.impE hi) (supp.allOpen.wk.impE hi)

theorem exists_unit_of_dot (f g : ZB) (N x y : PTm n) {m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] neg (dvd m (zabs (ZB.dot f g N x y))))
    (supp : Γ ⊢[PRAAx] supported g N y) :
    Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift N) ≐ one) ⋏
      neg (dvd (Syn.shift m) (zabs (f.val (var 0) (Syn.shift x))))) := by
  let t := rem (zabs (f.val (var 0) (Syn.shift x))) (Syn.shift m)
  let E : Fm PTm n := Fm.ex (lt (var 0) (Syn.shift N) ⋏
    (gcd (var 0) (Syn.shift N) ≐ one) ⋏ neg (t ≐ zero))
  have dec : Γ ⊢[PRAAx] E ⋎ neg E := by
    unfold E
    ipra_bdec
  refine .orE dec .hyp0 (.botE _ (h.wk.impE (dvd_dot f g N x y hm.wk (.allImpI (.impI ?_)) supp.wk)))
  refine .orE (eq_or_ne t zero) .hyp0 (.botE _ ?_)
  have miss : neg E :: Γ ⊢[PRAAx] neg E := .hyp0
  exact miss.shift.wk3.impE (.exOpen (.andI .hyp2 (.andI .hyp1 .hyp0)))

#print axioms dvd_dot
#print axioms exists_unit_of_dot

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
