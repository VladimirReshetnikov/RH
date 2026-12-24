import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueDistribution

/-! # A prime step in the descent on the gcd

Write the gcd d as p r and N as d q. If p divides q, the zero-index
term also vanishes. Otherwise it gives the scaling relation on the
orbit of a unit modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResidueLayer

open_ipra
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_congr)
open LeanProofs.IPRA.Analysis.RationalDivision (multiply_zero_right)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open ExpandingResidueOrbit (value subst_value expands)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x d p q r C u v e : PTm n}

private theorem regroup (q : PTm n) (hd : Γ ⊢[PRAAx] d ≐ p*r) :
    Γ ⊢[PRAAx] d*q ≐ r*(p*q) :=
  (congrMul (hd.eqTrans (mul_comm _ _)) (.eqRefl q)).eqTrans (mul_assoc _ _ _)

theorem of_dvd (h : Γ ⊢[PRAAx] below f (d*q) x d) (hn : Γ ⊢[PRAAx] le one (d*q))
    (hd : Γ ⊢[PRAAx] d ≐ p*r) (hr : Γ ⊢[PRAAx] lt r d)
    (hp : Γ ⊢[PRAAx] le one p) (hpq : Γ ⊢[PRAAx] dvd p q)
    (hw : Γ ⊢[PRAAx] regular f (d*q) x) (hs : Γ ⊢[PRAAx] rule f (d*q) x C p (r*q))
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] value f (d*q) x (d*u) ≐ scalarZero := by
  have eq := regroup q hd
  have off := all_lifts h hn eq hr hpq hu
  have atZero := lift h hn eq hr (LiftedGcd.of_dvd zero hpq hu)
  have e : Γ ⊢[PRAAx] r*u ≐ r*u+zero*(r*q) := by ipra_ring
  have z := (congrInst2 f (rem_of_eq (M := d*q) e) (.eqRefl x)).eqTrans atZero
  have start := (congrMul hd (.eqRefl u)).eqTrans (mul_assoc _ _ _)
  exact ipra_chain [
    congrInst2 f (rem_of_eq (M := d*q) start) (.eqRefl x),
    first_term hs hw hp off,
    multiply_congr (.eqRefl _) z,
    multiply_zero_right _]

private theorem multiple (h : Γ ⊢[PRAAx] below f (d*q) x d) (hn : Γ ⊢[PRAAx] le one (d*q))
    (hd : Γ ⊢[PRAAx] d ≐ p*r) (hr : Γ ⊢[PRAAx] lt r d)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hpq : Γ ⊢[PRAAx] gcd p q ≐ one)
    (hw : Γ ⊢[PRAAx] regular f (d*q) x) (hs : Γ ⊢[PRAAx] rule f (d*q) x C p (r*q))
    (hv : Γ ⊢[PRAAx] gcd v q ≐ one) :
    Γ ⊢[PRAAx] value f (d*q) x (p*(d*v)) ≐
      multiply (natCode C) (value f (d*q) x (d*v)) := by
  have off := other_lifts h hn (regroup q hd) hr hp hpq hv
  have eq := regroup v hd
  exact ipra_chain [
    congrInst2 f (rem_of_eq (M := d*q) (congrMul (.eqRefl p) eq)) (.eqRefl x),
    first_term hs hw (le_trans Common.one_le_two hp.andE₁) off,
    multiply_congr (.eqRefl _) (congrInst2 f (rem_of_eq eq.eqSymm) (.eqRefl x))]

theorem scaling (h : Γ ⊢[PRAAx] below f (d*q) x d) (hn : Γ ⊢[PRAAx] le one (d*q))
    (hd : Γ ⊢[PRAAx] d ≐ p*r) (hr : Γ ⊢[PRAAx] lt r d)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hpq : Γ ⊢[PRAAx] gcd p q ≐ one)
    (hw : Γ ⊢[PRAAx] regular f (d*q) x) (hs : Γ ⊢[PRAAx] rule f (d*q) x C p (r*q)) :
    Γ ⊢[PRAAx] expands f p q d C x := by
  unfold expands
  ipra_enter [hv] with [h,hn,hd,hr,hp,hpq,hw,hs] using [subst_below,subst_regular,subst_rule,
    subst_value,subst_multiply,subst_natCode,Fermat.subst_prime,↓Gcd.subst_gcd]
  exact multiple h hn hd hr hp hpq hw hs hv

theorem prime_step (h : Γ ⊢[PRAAx] below f (d*q) x d) (hn : Γ ⊢[PRAAx] le one (d*q))
    (hd : Γ ⊢[PRAAx] d ≐ p*r) (hr : Γ ⊢[PRAAx] lt r d) (hpos : Γ ⊢[PRAAx] le one r)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hw : Γ ⊢[PRAAx] regular f (d*q) x) (law : Γ ⊢[PRAAx] distributes f (d*q) x e)
    (he : Γ ⊢[PRAAx] le one e) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] value f (d*q) x (d*u) ≐ scalarZero := by
  have eq := (congrMul hd (.eqRefl q)).eqTrans (mul_assoc _ _ _)
  have hs := at_factor law hp (Common.one_le_mul _ _ hpos hq) eq
  ipra_cases eq_or_ne (rem q p) zero as [yes,no] with [h,hn,hd,hr,hq,hp,hw,hs,he,hu]
  · exact of_dvd h hn hd hr (le_trans Common.one_le_two hp.andE₁) yes hw hs hu
  · have cop := gcd_prime hp no
    exact ExpandingResidueOrbit.vanishes_on_units (scaling h hn hd hr hp cop hw hs)
      cop hu hq (le_trans hp.andE₁ (le_base_pw he))

#print axioms of_dvd
#print axioms scaling
#print axioms prime_step

end LeanProofs.IPRA.AnalyticNumberTheory.ResidueLayer
