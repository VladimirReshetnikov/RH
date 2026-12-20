import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Foundations.GapDecision

/-! # Divisibility of signed integers under addition and congruence

Use the absolute difference of the two natural components to test
divisibility, including sums that cancel. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open Coprime (dvd_of_eq' eq_of_dvd' dvd_trans' dvd_add' dvd_sub' dvd_mul' gcd_greatest')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zabs_neg_nat (c : PTm n) : Γ ⊢[PRAAx] zabs (-(ZT.ofNat c)) ≐ c :=
  (congrAdd (zero_monus c) (monus_zero c)).eqTrans (zero_add c)

theorem zabs_neg (a : ZT n) : Γ ⊢[PRAAx] zabs (-a) ≐ zabs a := by
  change Γ ⊢[PRAAx] monus a.neg a.pos + monus a.pos a.neg ≐ monus a.pos a.neg + monus a.neg a.pos
  exact add_comm _ _

private theorem zabs_of_le_neg_pos {a : ZT n} (h : Γ ⊢[PRAAx] le a.neg a.pos) :
    Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat (zabs a)) := by
  have hn : Γ ⊢[PRAAx] monus a.neg a.pos ≐ zero := h
  have hp : Γ ⊢[PRAAx] a.pos ≐ a.neg + monus a.pos a.neg := eq_add_of_le h
  have hz : Γ ⊢[PRAAx] zabs a ≐ monus a.pos a.neg :=
    (congrAdd (.eqRefl _) hn).eqTrans (add_zero _)
  apply ZT.derive
  simp only [ZT.toZ_ofNat]
  rw [natEq hz]
  have e := natEq hp
  simp only [Q.mk_add, map_add] at e
  simp only [ZT.toZ]
  linear_combination e

private theorem zabs_of_le_pos_neg {a : ZT n} (h : Γ ⊢[PRAAx] le a.pos a.neg) :
    Γ ⊢[PRAAx] ZT.eq a (-(ZT.ofNat (zabs a))) := by
  have e := zabs_of_le_neg_pos (a := -a) h
  apply ZT.derive
  have h1 := ZT.toZ_eq e
  have h2 := natEq (zabs_neg (Γ := Γ) a)
  simp only [ZT.toZ_neg, ZT.toZ_ofNat] at h1 ⊢
  rw [← h2]
  linear_combination -h1

private theorem dvd_zabs_diff {d x y : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hx : Γ ⊢[PRAAx] dvd d x) (hy : Γ ⊢[PRAAx] dvd d y)
    {u : ZT n} (hu : Γ ⊢[PRAAx] ZT.eq u ⟨x, y⟩) :
    Γ ⊢[PRAAx] dvd d (zabs u) := by
  refine .orE (le_total y x) ?_ ?_
  · let c := monus x y
    have hle : ((le y x) :: Γ) ⊢[PRAAx] x ≐ y + c := eq_add_of_le Prf.hyp0
    have hz : ((le y x) :: Γ) ⊢[PRAAx] zabs u ≐ c := by
      have eu : ZT.toZ ((le y x) :: Γ) u = ZT.toZ ((le y x) :: Γ) (ZT.ofNat c) := by
        rw [ZT.toZ_eq hu.wk]
        simp only [ZT.toZ_ofNat]
        dsimp only [ZT.toZ]
        rw [natEq hle]
        simp only [Q.mk_add, map_add]
        ring
      exact (zabs_congr eu).eqTrans (zabs_ofNat c)
    exact dvd_congr hz.eqSymm (dvd_sub' hd.wk (dvd_congr (hle.eqTrans (add_comm y c)) hx.wk) hy.wk)
  · let c := monus y x
    have hle : ((le x y) :: Γ) ⊢[PRAAx] y ≐ x + c := eq_add_of_le Prf.hyp0
    have hz : ((le x y) :: Γ) ⊢[PRAAx] zabs u ≐ c := by
      have eu : ZT.toZ ((le x y) :: Γ) u = ZT.toZ ((le x y) :: Γ) (-(ZT.ofNat c)) := by
        rw [ZT.toZ_eq hu.wk]
        simp only [ZT.toZ_neg, ZT.toZ_ofNat]
        dsimp only [ZT.toZ]
        rw [natEq hle]
        simp only [Q.mk_add, map_add]
        ring
      exact (zabs_congr eu).eqTrans (zabs_neg_nat c)
    exact dvd_congr hz.eqSymm (dvd_sub' hd.wk (dvd_congr (hle.eqTrans (add_comm x c)) hy.wk) hx.wk)

private theorem dvd_zabs_sum_pos {d x y : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hx : Γ ⊢[PRAAx] dvd d x) (hy : Γ ⊢[PRAAx] dvd d y)
    {u : ZT n} (hu : Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat (x + y))) :
    Γ ⊢[PRAAx] dvd d (zabs u) :=
  dvd_congr ((zabs_congr (ZT.toZ_eq hu)).eqTrans (zabs_ofNat (x + y))).eqSymm (dvd_add' hd hx hy)

private theorem dvd_zabs_sum_neg {d x y : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hx : Γ ⊢[PRAAx] dvd d x) (hy : Γ ⊢[PRAAx] dvd d y)
    {u : ZT n} (hu : Γ ⊢[PRAAx] ZT.eq u (-(ZT.ofNat (x + y)))) :
    Γ ⊢[PRAAx] dvd d (zabs u) :=
  dvd_congr ((zabs_congr (ZT.toZ_eq hu)).eqTrans (zabs_neg_nat (x + y))).eqSymm (dvd_add' hd hx hy)

theorem dvd_zabs_add {d : PTm n} {a b : ZT n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ha : Γ ⊢[PRAAx] dvd d (zabs a)) (hb : Γ ⊢[PRAAx] dvd d (zabs b)) :
    Γ ⊢[PRAAx] dvd d (zabs (a + b)) := by
  refine .orE (le_total a.neg a.pos) ?_ ?_
  · refine .orE (le_total b.neg b.pos) ?_ ?_
    · refine dvd_zabs_sum_pos hd.wk.wk ha.wk.wk hb.wk.wk (ZT.derive ?_)
      have ea := ZT.toZ_eq (zabs_of_le_neg_pos (Γ := le b.neg b.pos :: le a.neg a.pos :: Γ) Prf.hyp1)
      have eb := ZT.toZ_eq (zabs_of_le_neg_pos (Γ := le b.neg b.pos :: le a.neg a.pos :: Γ) Prf.hyp0)
      rw [ZT.toZ_add, ea, eb]
      simp only [ZT.toZ_ofNat, Q.mk_add, map_add]
    · refine dvd_zabs_diff hd.wk.wk ha.wk.wk hb.wk.wk (ZT.derive ?_)
      have ea := ZT.toZ_eq (zabs_of_le_neg_pos (Γ := le b.pos b.neg :: le a.neg a.pos :: Γ) Prf.hyp1)
      have eb := ZT.toZ_eq (zabs_of_le_pos_neg (Γ := le b.pos b.neg :: le a.neg a.pos :: Γ) Prf.hyp0)
      rw [ZT.toZ_add, ea, eb]
      simp only [ZT.toZ_neg, ZT.toZ_ofNat]
      dsimp only [ZT.toZ]
      ring
  · refine .orE (le_total b.neg b.pos) ?_ ?_
    · refine dvd_zabs_diff hd.wk.wk hb.wk.wk ha.wk.wk (ZT.derive ?_)
      have ea := ZT.toZ_eq (zabs_of_le_pos_neg (Γ := le b.neg b.pos :: le a.pos a.neg :: Γ) Prf.hyp1)
      have eb := ZT.toZ_eq (zabs_of_le_neg_pos (Γ := le b.neg b.pos :: le a.pos a.neg :: Γ) Prf.hyp0)
      rw [ZT.toZ_add, ea, eb]
      simp only [ZT.toZ_neg, ZT.toZ_ofNat]
      dsimp only [ZT.toZ]
      ring
    · refine dvd_zabs_sum_neg hd.wk.wk ha.wk.wk hb.wk.wk (ZT.derive ?_)
      have ea := ZT.toZ_eq (zabs_of_le_pos_neg (Γ := le b.pos b.neg :: le a.pos a.neg :: Γ) Prf.hyp1)
      have eb := ZT.toZ_eq (zabs_of_le_pos_neg (Γ := le b.pos b.neg :: le a.pos a.neg :: Γ) Prf.hyp0)
      rw [ZT.toZ_add, ea, eb]
      simp only [ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_add, map_add]
      ring

/-- A natural number and a congruent signed integer vanish modulo the same positive modulus. -/
theorem dvd_zabs_iff_of_dvd_sub {m c : PTm n} {a : ZT n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hd : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat c - a))) :
    Γ ⊢[PRAAx] Fm.iff (dvd m c) (dvd m (zabs a)) := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine dvd_congr (zabs_congr ?_) (dvd_zabs_add hm.wk
      (dvd_congr (zabs_ofNat c).eqSymm Prf.hyp0) (dvd_congr (zabs_neg _).eqSymm hd.wk))
    rw [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_sub]
    ring
  · refine dvd_congr ((zabs_congr ?_).eqTrans (zabs_ofNat c)) (dvd_zabs_add hm.wk hd.wk Prf.hyp0)
    rw [ZT.toZ_add,ZT.toZ_sub,sub_add_cancel]

#print axioms zabs_neg
#print axioms dvd_zabs_add
#print axioms dvd_zabs_iff_of_dvd_sub

end LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
