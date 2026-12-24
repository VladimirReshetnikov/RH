import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.LiftedGcd

/-! # Vanishing below a gcd bound

A nonzero lift index can only contribute if it keeps the gcd at least
as large as the cutoff. Use the gcd of the unreduced argument to test
this, while keeping the quantified variable in the invariant below N. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResidueLayer

open_ipra
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open ExpandingResidueOrbit (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x d t p q r j u v : PTm n}

def below (f : PTm 2) (N x d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ lt (gcd (var 0) (Syn.shift N)) (Syn.shift d) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ scalarZero)
ipra_subst below [Syn.subst_shift,Syn.shift_subst,↓Gcd.subst_gcd,subst_inst2,subst_scalarZero]

theorem below_at (h : Γ ⊢[PRAAx] below f N x d)
    (ht : Γ ⊢[PRAAx] lt t N) (hg : Γ ⊢[PRAAx] lt (gcd t N) d) :
    Γ ⊢[PRAAx] inst2 f t x ≐ scalarZero := by
  ipra_elim h at t with [ht,hg] using [below,↓Gcd.subst_gcd,subst_inst2,subst_scalarZero]

theorem reduced (h : Γ ⊢[PRAAx] below f N x d)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] lt (gcd t N) d) :
    Γ ⊢[PRAAx] value f N x t ≐ scalarZero :=
  below_at h (div_mod_at (x := t) (Common.pos_of_one_le hn)).andE₂
    (lt_congr (Gcd.gcd_rem t N).eqSymm (.eqRefl d) hg)

theorem lift (h : Γ ⊢[PRAAx] below f N x d) (hn : Γ ⊢[PRAAx] le one N)
    (eq : Γ ⊢[PRAAx] N ≐ r*(p*q)) (hr : Γ ⊢[PRAAx] lt r d)
    (hc : Γ ⊢[PRAAx] gcd (u+j*q) (p*q) ≐ one) :
    Γ ⊢[PRAAx] value f N x (r*u+j*(r*q)) ≐ scalarZero := by
  have e : Γ ⊢[PRAAx] r*u+j*(r*q) ≐ r*(u+j*q) := by ipra_ring
  have g := (Gcd.congrGcd e eq).eqTrans (LiftedGcd.scale r hc)
  exact reduced h hn (lt_congr g.eqSymm (.eqRefl d) hr)

theorem all_lifts (h : Γ ⊢[PRAAx] below f N x d) (hn : Γ ⊢[PRAAx] le one N)
    (eq : Γ ⊢[PRAAx] N ≐ r*(p*q)) (hr : Γ ⊢[PRAAx] lt r d)
    (hpq : Γ ⊢[PRAAx] dvd p q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] ResidueSum.vanishes f N x (r*u) (r*q) p := by
  unfold ResidueSum.vanishes
  ipra_enter [_hj,_pos] with [h,hn,eq,hr,hpq,hu] using [subst_below,subst_value,
    subst_scalarZero,↓Gcd.subst_gcd,dvd,rem,subst_ap2]
  exact lift h hn eq hr (LiftedGcd.of_dvd _ hpq hu)

theorem other_lifts (h : Γ ⊢[PRAAx] below f N x d) (hn : Γ ⊢[PRAAx] le one N)
    (eq : Γ ⊢[PRAAx] N ≐ r*(p*q)) (hr : Γ ⊢[PRAAx] lt r d)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hpq : Γ ⊢[PRAAx] gcd p q ≐ one)
    (hv : Γ ⊢[PRAAx] gcd v q ≐ one) :
    Γ ⊢[PRAAx] ResidueSum.vanishes f N x (r*(p*v)) (r*q) p := by
  unfold ResidueSum.vanishes
  ipra_enter [hj,pos] with [h,hn,eq,hr,hp,hpq,hv] using [subst_below,subst_value,
    subst_scalarZero,↓Gcd.subst_gcd,Fermat.subst_prime]
  exact lift h hn eq hr (LiftedGcd.off_zero hp hpq hv pos hj)

#print axioms below_at
#print axioms reduced
#print axioms lift
#print axioms all_lifts
#print axioms other_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.ResidueLayer
