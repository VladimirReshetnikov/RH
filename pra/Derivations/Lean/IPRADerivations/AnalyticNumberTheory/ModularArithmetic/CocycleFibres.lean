import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CocycleTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TwistedResidueClasses

/-! # Twisted compatibility from conjugate cocycle values

Index each product by its ordered pair (u,v). The arrays r and t
give the cocycle values of the conjugating element and the product
respectively. Only pairs on the same fibre require these equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m u : PTm n}

def transport (x r t : ZB) (m e w u v : PTm n) :=
  step m (pw (ratio m u v) e) (r.val (pairT u v) w) (x.val u w) (t.val (pairT u v) w) ⋏
  step m one (x.val v w) (r.val (pairT u v) w) (t.val (pairT u v) w)
ipra_subst transport [subst_step,pw,subst_ap2,subst_ratio,ZB.subst_val,subst_pairT]

def fibre (x r t : ZB) (N m e w u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (N*m)) ⟶ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⟶
    (rem (var 0) (Syn.shift N) ≐ Syn.shift (rem u N)) ⟶
    transport x r t (Syn.shift m) (Syn.shift e) (Syn.shift w) (Syn.shift u) (var 0))
ipra_subst fibre [↓Gcd.subst_gcd,rem,subst_ap2,subst_transport]

def conjugates (x r t : ZB) (N m e w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (N*m)) ⟶ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⟶
    fibre x r t (Syn.shift N) (Syn.shift m) (Syn.shift e) (Syn.shift w) (var 0))
ipra_subst conjugates [↓Gcd.subst_gcd,subst_fibre]

theorem fibre_twist (x r t : ZB) (e w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (uu : Γ ⊢[PRAAx] gcd u (N*m) ≐ one)
    (h : Γ ⊢[PRAAx] fibre x r t N m e w u) :
    Γ ⊢[PRAAx] twistRow x N m e w u := by
  have unit := Gcd.coprime_divisors uu (dvd_refl u) (dvd_of_multiple (mul_comm N m))
  have row := h.allOpen
  simp only [Syn.shift,PTm.subst_mul,rem,subst_ap2] at row
  unfold twistRow
  ipra_enter [hv,uv,same] with [hm,unit] using [↓Gcd.subst_gcd,rem,pw,subst_ap2]
  have prod := ((row.wk.wk.wk.impE hv).impE uv).impE same
  exact twist_of_steps _ _ hm unit prod.andE₁ prod.andE₂

theorem compatible (x r t : ZB) (e w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] conjugates x r t N m e w) :
    Γ ⊢[PRAAx] twistCompatible x N m e w := by
  have rows := h.allOpen
  simp only [Syn.shift,PTm.subst_mul] at rows
  unfold twistCompatible
  ipra_enter [hu,uu] with [hm]
  exact fibre_twist x r t _ _ hm uu ((rows.wk2.impE hu).impE uu)

#print axioms subst_transport
#print axioms subst_fibre
#print axioms subst_conjugates
#print axioms fibre_twist
#print axioms compatible

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle
