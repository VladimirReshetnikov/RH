import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCodeExt

/-! A primitive reverse row for every local record.

The program leaves any row with a unit entry unchanged. If the
search misses, substitute a coordinate row at its returned index.
This gives a total choice of a unit pivot modulo p², even for a
record whose input row vanishes. The local image tests will still
have to hold for the row actually used. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLocalUnit

open_ipra
open SpreadNeighborPivot (scan index subst_scan subst_index found)
open SpreadNeighborTag (choose subst_choose yes no)
open SpreadNeighborCodeExt (decoded decoded_at repack subst_repack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (r : PTm 2) (p i x t : PTm n) :=
  choose r p i x (inst2 r t x) (eqb (index r p i x) t)

def row (r : PTm 2) (P I : PTm 1) : PTm 2 :=
  value r (inst1 P (var 1)) (inst1 I (var 1)) (var 1) (var 0)

def address (z : PTm n) :=
  pairT (fstT z) (pairT (repack (fstT (sndT z))) (sndT (sndT z)))

def pivot (r : PTm 2) (p i z : PTm n) := index r p i (address z)

ipra_subst value [subst_choose,subst_index]
ipra_subst address [subst_repack]
ipra_subst pivot [subst_index,subst_address]

theorem row_at (r : PTm 2) (P I : PTm 1) (x t : PTm n) :
    inst2 (row r P I) t x = value r (inst1 P x) (inst1 I x) x t := by
  ipra_eval [row,subst_value,subst_inst1]

theorem address_at (l d y : PTm n) :
    Γ ⊢[PRAAx] address (pairT l (pairT d y)) ≐ pairT l (pairT (repack d) y) := by
  unfold address
  ipra_rw* [fst_pair,snd_pair] using [subst_repack]

theorem inside (r : PTm 2) (p i z : PTm n) :
    Γ ⊢[PRAAx] lt (pivot r p i z) (succ i) :=
  Common.succ_le_succ (Common.monus_le_self _ _)

theorem unchanged (r : PTm 2) (p i x t : PTm n) (h : Γ ⊢[PRAAx] lt (scan r p i x) (succ i)) :
    Γ ⊢[PRAAx] value r p i x t ≐ inst2 r t x :=
  yes _ _ h

theorem nonzero (r : PTm 2) (p i x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] neg (rem (value r p i x (index r p i x)) p ≐ zero) := by
  ipra_rcases lt_or_le (scan r p i x) (succ i) as hit | miss with [hp]
  · ipra_rw [unchanged r _ _ _ _ hit]
    exact (found r _ _ _ hit).andE₂.andE₁
  · unfold value
    ipra_rw [no _ _ miss,eqb_of_eq (.eqRefl (index r p i x)),Euler.rem_small hp hp]
    exact .impI (succ_ne_zero Prf.hyp0)

theorem unit (r : PTm 2) (P I : PTm 1) (p i l d y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] inst1 P (pairT l (pairT (repack d) y)) ≐ p)
    (b : Γ ⊢[PRAAx] inst1 I (pairT l (pairT (repack d) y)) ≐ i) :
    let z := pairT l (pairT d y)
    Γ ⊢[PRAAx] gcd (inst2 (decoded (row r P I)) (pivot r p i z) z) (p*p) ≐ one := by
  intro z
  refine (SpreadNeighborNormalize.unit_pivot hp ?_).andE₂
  unfold z pivot
  ipra_rw [decoded_at,address_at] using [subst_index]
  rw [row_at]
  ipra_rw [a,b] using [subst_value]
  exact nonzero r _ _ _ hp.andE₁

#print axioms unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLocalUnit
