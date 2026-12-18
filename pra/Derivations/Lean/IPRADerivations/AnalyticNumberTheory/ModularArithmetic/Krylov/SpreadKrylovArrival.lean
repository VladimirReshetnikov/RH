import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovFlag

/-! The first possible nonzero terminal coordinate occurs at
step L and is the product of the L edge coefficients. Units on
the chain make this product a unit, even for a composite modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def units (d : PTm 2) (p L z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    gcd (inst2 d (var 0) (Syn.shift z)) (Syn.shift p) ≐ one)

def expected (d : PTm 2) (L t z : PTm n) :=
  eqb t L * ap2 (prodF d) t z

def arrival (v d : PTm 2) (p L z : PTm n) :=
  Fm.all (le (var 0) (Syn.shift L) ⟶
    rem (inst2 v (Syn.shift L) (pairT (var 0) (Syn.shift z))) (Syn.shift p) ≐
      rem (expected d (Syn.shift L) (var 0) (Syn.shift z)) (Syn.shift p))

ipra_subst expected
ipra_subst arrival [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem unit_product (d : PTm 2) (p L z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] units d p L z) :
    Γ ⊢[PRAAx] gcd (ap2 (prodF d) L z) p ≐ one := by
  ipra_induct_upto L using [gcd,subst_ex2,subst_ap2]
  · exact (congrGcd (prod_zero _ _) (.eqRefl _)).eqTrans (PowerResidue.gcd_one_left p)
  · ipra_step [ih,hi] with [hp] using [gcd,subst_ex2,subst_ap2]
    exact (congrGcd (prod_succ _ _ _) (.eqRefl _)).eqTrans (Euler.cop_mul hp ih (a.allOpen.wk2.impE hi))

theorem early (d : PTm 2) (L t z : PTm n) (ht : Γ ⊢[PRAAx] lt t L) :
    Γ ⊢[PRAAx] expected d L t z ≐ zero :=
  (congrMul (eqb_zero_of_lt ht) (.eqRefl _)).eqTrans (zero_mul _)

theorem last_unit (d : PTm 2) (p L z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] units d p L z) :
    Γ ⊢[PRAAx] gcd (expected d L L z) p ≐ one := by
  have e := (congrMul (eqb_of_eq (Γ := Γ) (.eqRefl L)) (.eqRefl (ap2 (prodF d) L z))).eqTrans (one_mul _)
  exact (congrGcd e (.eqRefl _)).eqTrans (unit_product _ _ _ _ hp a)

theorem terminal (X : PTm 3) (v h d : PTm 2) (p N L z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] flag X h d p N L z) (hl : Γ ⊢[PRAAx] inst2 h L z ≐ L)
    (b : Γ ⊢[PRAAx] leading v h d p N z zero)
    (e : Γ ⊢[PRAAx] columns X v p N L z) :
    Γ ⊢[PRAAx] arrival v d p L z := by
  unfold arrival
  ipra_enter [ht] with [hp,hn,a,hl,b,e] using [subst_flag,subst_leading,subst_columns,subst_expected]
  have r := travel X _ _ _ _ _ _ _ _ hp hn a b e ht
  exact at_front _ _ _ _ _ _ _ _ r hn (le_congr (.eqRefl _) hl.eqSymm ht)

#print axioms last_unit
#print axioms terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
