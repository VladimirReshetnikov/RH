import IPRADerivations.Algebra.PolynomialWords.NewtonBasis

/-!
# Inverting the Stirling transform modulo a positive integer

Search the original coefficients backwards for a discrepancy. In the
corresponding transformed column every earlier row is zero, every later
row agrees modulo the modulus, and the diagonal entry is one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.PolynomialWords.NewtonGrid

open_ipra
open LeanProofs.IPRA.Combinatorics.Stirling (stir_above stir_diag)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def reverseData (m N x y : PTm n) := pairT (pairT m N) (pairT x y)

private def reverseTest (f g : PTm 2) : PTm 2 :=
  let z := var (n := 2) 1
  let i := monus (sndT (fstT z)) (succ (var 0))
  let m := fstT (fstT z)
  eqb (rem (inst2 f i (fstT (sndT z))) m) (rem (inst2 g i (sndT (sndT z))) m)

private theorem reverse_test_at (f g : PTm 2) (m N x y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (reverseTest f g) k (reverseData m N x y) ≐
      eqb (rem (inst2 f (monus N (succ k)) x) m) (rem (inst2 g (monus N (succ k)) y) m) := by
  ipra_eval! [reverseTest, reverseData, subst_eqb, subst_inst2]

/-- Number of consecutive matching coefficients at the high end. -/
private def reverseOffset (f g : PTm 2) (m N x y : PTm n) :=
  Search.mu (reverseTest f g) N (reverseData m N x y)
ipra_subst reverseOffset [Search.mu, reverseData]

private theorem scanned (f g : PTm 2) (m N x y j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N)
    (seen : Γ ⊢[PRAAx] lt (monus N (succ j)) (reverseOffset f g m N x y)) :
    Γ ⊢[PRAAx] rem (inst2 f j x) m ≐ rem (inst2 g j y) m := by
  have ne := Search.search_minimal (f := reverseTest f g) seen
  have back := (congrMonus (.eqRefl N) (Common.monus_succ_of_lt hj).eqSymm).eqTrans
    (Common.monus_monus_of_le (le_of_lt hj))
  refine (rem_of_eq (congrInst2 f back.eqSymm (.eqRefl x))).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_of_eq (congrInst2 g back (.eqRefl y)))
  exact Common.eq_of_eqb_ne (.impI (ne.wk.impE ((reverse_test_at _ _ _ _ _ _ _).eqTrans Prf.hyp0)))

private theorem diagonal (f : PTm 2) (x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (column f) i (pairT i x) ≐ inst2 f i x :=
  (column_at f x i i).eqTrans ((congrMul (.eqRefl _) (stir_diag i)).eqTrans (Common.mul_one_right _))

private theorem read_last (f g : PTm 2) (m N x y k i : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hi : Γ ⊢[PRAAx] lt i N)
    (split : Γ ⊢[PRAAx] N ≐ succ k + i)
    (hk : Γ ⊢[PRAAx] k ≐ reverseOffset f g m N x y)
    (e : Γ ⊢[PRAAx] rem (inst2 (transform f) i (pairT N x)) m ≐
      rem (inst2 (transform g) i (pairT N y)) m) :
    Γ ⊢[PRAAx] rem (inst2 f i x) m ≐ rem (inst2 g i y) m := by
  refine (rem_of_eq (diagonal f x i).eqSymm).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_of_eq (diagonal g y i))
  refine PowerGrid.isolate (column f) (column g) (pairT i x) (pairT i y) N i m hm hi ?_ ?_ ?_
  · ipra_enter [before] using [subst_pairT]
    ipra_rw [column_at, column_at]
    exact rem_of_eq ((mul_eq_zero_of_right (stir_above before)).eqTrans
      (mul_eq_zero_of_right (stir_above before)).eqSymm)
  · ipra_enter [after,hN] with [split,hk] using [subst_pairT, subst_reverseOffset]
    ipra_scope j _ _ shifting [m,N,x,y]
    ipra_rw [column_at, column_at]
    refine Division.rem_mul_congr_all (scanned f g m' N' x' y' j hN ?_) (.eqRefl _)
    refine lt_congr (.eqRefl _) hk ?_
    ipra_le [N', j, Syn.shift] sl after with natEq (eq_add_of_le hN) - natEq split
  · exact (rem_of_eq (transform_at f N x i).eqSymm).eqTrans
      (e.eqTrans (rem_of_eq (transform_at g N y i)))

/-- Congruence of the transformed coefficients reflects congruence of the original coefficients. -/
theorem invert (f g : PTm 2) (m N x y j : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 (transform f) (var 0) (pairT (Syn.shift N) (Syn.shift x))) (Syn.shift m) ≐
      rem (inst2 (transform g) (var 0) (pairT (Syn.shift N) (Syn.shift y))) (Syn.shift m))) :
    Γ ⊢[PRAAx] rem (inst2 f j x) m ≐ rem (inst2 g j y) m := by
  let k := reverseOffset f g m N x y
  ipra_cases (lt_or_le k N) as [hit,done] with [hm,hj,h]
  · let i := monus N (succ k)
    have hi := Common.monus_succ_lt N k hit
    have bad := (Search.search_spec (Γ := lt k N :: Γ) (f := reverseTest f g)
      N zero (reverseData m N x y)).andE₂.andE₁.impE hit
    have ne := Common.ne_of_eqb_zero ((reverse_test_at f g m N x y k).eqSymm.eqTrans bad)
    refine .botE _ (ne.impE (read_last f g m N x y k i hm hi (eq_add_of_le hit) (.eqRefl _) ?_))
    ipra_elim h at i with [hi] using [subst_inst2, subst_pairT]
  · exact scanned f g m N x y j hj (lt_of_lt_of_le (Common.monus_succ_lt N j hj) done)

#print axioms invert

end LeanProofs.IPRA.Algebra.PolynomialWords.NewtonGrid
