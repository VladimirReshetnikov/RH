import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenbergIntertwiner
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCyclicChart
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaling

/-! # Preserving an invariant companion under a last-row perturbation

An intertwiner into either matrix is determined by its first row.
If the two matrices admit a common irreducible block, any nonzero
intertwiner determines the same normalized embedding of that block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d A B C U X M z : PTm n} {S D : PTm 2}

theorem first_row_action (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (r : Γ ⊢[PRAAx] row p N d U zero ≐ row p d d (unit p d) zero)
    (hm : Γ ⊢[PRAAx] lt M (size p d d)) :
    Γ ⊢[PRAAx] row p N d (mul p N d d U M) zero ≐ row p d d M zero := by
  have h := le_trans Common.one_le_two hp
  exact (row_mul _ _ _ _ h hn).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) r).eqTrans
    ((row_mul _ _ _ _ h hd).eqSymm.eqTrans (row_eq _ _ _ _ (unit_mul hp hm))))

theorem normalized_hessenberg_map (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] sameHead p N A B) (v : Γ ⊢[PRAAx] hessenberg p N B)
    (chart : Γ ⊢[PRAAx] rowChart S p d C z) (units : Γ ⊢[PRAAx] rightUnits S D p d z)
    (r : Γ ⊢[PRAAx] row p N d U zero ≐ row p d d (unit p d) zero)
    (b : Γ ⊢[PRAAx] mul p N N d B U ≐ mul p N d d U C)
    (hx : Γ ⊢[PRAAx] lt X (size p N d)) (nz : Γ ⊢[PRAAx] neg (X ≐ zero))
    (e : Γ ⊢[PRAAx] mul p N N d A X ≐ mul p N d d X C) :
    Γ ⊢[PRAAx] mul p N N d A U ≐ mul p N d d U C := by
  have q := le_trans Common.one_le_two hp
  have k : Γ ⊢[PRAAx] neg (row p N d X zero ≐ zero) :=
    .impI (nz.wk.impE (hessenberg_unique hp.wk hn.wk h.wk v.wk hx.wk (zero_lt _ _ q.wk)
      e.wk (zero_intertwines _ _ _ _ q.wk) (Prf.hyp0.eqTrans (row_zero _ q.wk hn.wk).eqSymm)))
  have u := row_lt N d X zero q
  have s := rowChart_at chart u
  have a := rightUnits_at units (OrderTactics.one_le_of_ne_zero k) u
  have m := intertwines_comp q b s.andE₂.andE₁.eqSymm
  have f := (first_row_action hp hn hd r s.andE₁).eqTrans s.andE₂.andE₂
  have w := hessenberg_unique hp hn h v hx (mul_lt _ _ _ _ _ q) e m f.eqSymm
  have t := (mul_eq _ _ _ _ (.eqRefl _) w.eqSymm).eqTrans
    (e.eqTrans ((mul_eq _ _ _ _ w (.eqRefl _)).eqTrans m.eqSymm))
  refine (mul_restore hp a (mul_lt _ _ _ _ _ q)).eqSymm.eqTrans
    ((mul_eq _ _ _ _ ?_ (.eqRefl _)).eqTrans ((mul_restore hp a (mul_lt _ _ _ _ _ q)).eqTrans b))
  exact (mul_assoc _ _ _ _ _ _ _ q).eqTrans (t.eqTrans (mul_assoc _ _ _ _ _ _ _ q).eqSymm)

theorem hessenberg_map (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] sameHead p N A B) (v : Γ ⊢[PRAAx] hessenberg p N B)
    (chart : Γ ⊢[PRAAx] rowChart S p d C z) (units : Γ ⊢[PRAAx] rightUnits S D p d z)
    (r : Γ ⊢[PRAAx] row p N d U zero ≐ row p d d (unit p d) zero)
    (b : Γ ⊢[PRAAx] mul p N N d B U ≐ mul p N d d U C)
    (w : Γ ⊢[PRAAx] lt one (homCount p N d A C)) :
    Γ ⊢[PRAAx] mul p N N d A U ≐ mul p N d d U C := by
  ipra_cases (eq_or_ne (mul p N N d A U) (mul p N d d U C)) as [yes,no]
    with [hp,hn,hd,h,v,chart,units,r,b,w]
  · exact yes
  refine lt_irrefl _ _ (lt_congr (.eqRefl _) (trivial_of_zero (le_trans Common.one_le_two hp) ?_) w)
  ipra_enter [hx,e] with [hp,hn,hd,h,v,chart,units,r,b,no] using
    [subst_mul,subst_size,subst_unit,subst_row,subst_sameHead,subst_hessenberg,subst_rowChart,subst_rightUnits]
  ipra_cases (eq_or_ne (var 0) zero) as [yes,nz] with [hp,hn,hd,h,v,chart,units,r,b,no,hx,e]
  · exact yes
  exact .botE _ (no.impE (normalized_hessenberg_map hp hn hd h v chart units r b hx nz e))

#print axioms normalized_hessenberg_map
#print axioms hessenberg_map

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
