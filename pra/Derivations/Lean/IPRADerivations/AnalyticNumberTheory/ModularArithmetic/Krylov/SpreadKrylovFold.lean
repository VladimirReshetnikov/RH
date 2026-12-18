import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovRectangle

/-! Pack the strict upper triangle of the test columns into
r rows of length 2r+1. Row a holds columns a+1 and 2r−a,
reading the latter from the right endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def foldEntry (b : PTm 2) (L z a c : PTm n) :=
  cut c (succ a) (inst2 b c (pairT (succ a) z))
    (inst2 b (monus L c) (pairT (monus L a) z))

ipra_subst foldEntry

def folded (b : PTm 2) : PTm 3 :=
  foldEntry b (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

def triangle (b : PTm 2) (p r z : PTm n) :=
  rectangle (folded b) p r (succ (r+r)) (pairT (r+r) z)

ipra_subst triangle

theorem folded_at (b : PTm 2) (a c L z : PTm n) :
    Γ ⊢[PRAAx] inst3 (folded b) a c (pairT L z) ≐ foldEntry b L z a c := by
  ipra_eval [folded,subst_foldEntry]

theorem short_at (b : PTm 2) (i j L z : PTm n) (h : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] inst3 (folded b) (pred j) i (pairT L z) ≐ inst2 b i (pairT j z) := by
  have e := Common.pos_of_one_le (le_trans (Common.one_le_succ _) h)
  refine (folded_at _ _ _ _ _).eqTrans ((cut_before _ _ (lt_congr (.eqRefl _) e h)).eqTrans ?_)
  ipra_rw [← e] using [subst_inst2]

theorem long_at (b : PTm 2) (i j L z : PTm n)
    (h : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] inst3 (folded b) (monus L j) (monus L i) (pairT L z) ≐ inst2 b i (pairT j z) := by
  have hi := le_trans (le_of_lt h) hj
  have e : Γ ⊢[PRAAx] lt (monus L j) (monus L i) := by
    ipra_le! with [h,eq_add_of_le hi,eq_add_of_le hj]
  refine (folded_at _ _ _ _ _).eqTrans ((cut_after _ _ e).eqTrans ?_)
  ipra_rw [Common.monus_monus_of_le hi,Common.monus_monus_of_le hj] using [subst_inst2]

theorem triangle_at (b : PTm 2) (p r x y i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] le j (r+r))
    (same : Γ ⊢[PRAAx] triangle b p r x ≐ triangle b p r y) :
    Γ ⊢[PRAAx] rem (inst2 b i (pairT j x)) p ≐ rem (inst2 b i (pairT j y)) p := by
  ipra_cases (lt_or_le r j) as [long,short] with [hp,hi,hj,same]
  · have a : lt r j :: Γ ⊢[PRAAx] lt (monus (r+r) j) r := by ipra_le! with [long,eq_add_of_le hj]
    have e := cell_at _ _ _ _ _ _ _ _ hp a (Order.lt_succ_of_le (Common.monus_le_self _ i)) same
    ipra_rw [long_at _ _ _ _ _ hi hj,long_at _ _ _ _ _ hi hj] at e using [subst_inst2,subst_inst3]
    exact e
  · have a := le_congr (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)) (.eqRefl _) short
    have c := Order.lt_succ_of_le (le_trans (le_of_lt hi) hj)
    have e := cell_at _ _ _ _ _ _ _ _ hp a c same
    ipra_rw [short_at _ _ _ _ _ hi,short_at _ _ _ _ _ hi] at e using [subst_inst2,subst_inst3]
    exact e

#print axioms triangle_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
