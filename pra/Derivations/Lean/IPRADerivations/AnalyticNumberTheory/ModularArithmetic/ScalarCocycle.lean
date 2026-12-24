import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # Scalar cocycle identities modulo a positive integer

A step records z(gh) = z(g) + a(g) z(h) at a single product. The
conjugation identity compares two factorizations of the same product.
Sah's identity only needs equality of the values on gh and hg. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_neg)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m a b : PTm n} {x y r s t : ZT n}

def step (m a : PTm n) (x y t : ZT n) :=
  dvd m (zabs (t - (x + ZT.ofNat a * y)))
ipra_subst step [dvd,rem,subst_ap2,subst_zabs,ZT.subst_sub,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]

/-- If rα = βr and β acts trivially, then z(β) = a(r) z(α). -/
theorem conjugate (hm : Γ ⊢[PRAAx] le one m)
    (left : Γ ⊢[PRAAx] step m a r x t) (right : Γ ⊢[PRAAx] step m one y r t) :
    Γ ⊢[PRAAx] dvd m (zabs (y - ZT.ofNat a * x)) := by
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_one_le hm) left
    (dvd_congr (zabs_neg _).eqSymm right))
  ipra_lc

/-- If β acts trivially then z(β) is the difference z(βg) − z(g). -/
theorem difference (h : Γ ⊢[PRAAx] step m one r x y) :
    Γ ⊢[PRAAx] dvd m (zabs (r - (y-x))) := by
  refine dvd_congr (zabs_congr ?_) (dvd_congr (zabs_neg _).eqSymm h)
  ipra_lc

theorem sah (hm : Γ ⊢[PRAAx] le one m)
    (left : Γ ⊢[PRAAx] step m a x y s) (right : Γ ⊢[PRAAx] step m b y x t)
    (agree : Γ ⊢[PRAAx] dvd m (zabs (s-t))) :
    Γ ⊢[PRAAx] dvd m (zabs ((ZT.ofNat a * y - y) - (ZT.ofNat b * x - x))) := by
  have pos := Common.pos_of_one_le hm
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add pos (dvd_congr (zabs_neg _).eqSymm left)
    (dvd_zabs_add pos right agree))
  ipra_lc

theorem sah_trivial (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] le one a)
    (left : Γ ⊢[PRAAx] step m a x y s) (right : Γ ⊢[PRAAx] step m one y x t)
    (agree : Γ ⊢[PRAAx] dvd m (zabs (s-t))) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (monus a one) * y)) := by
  refine dvd_congr (zabs_congr ?_) (sah hm left right agree)
  ipra_lc ZT.toZ Γ y * natEq (eq_add_of_le ha)

#print axioms subst_step
#print axioms conjugate
#print axioms difference
#print axioms sah
#print axioms sah_trivial

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle
