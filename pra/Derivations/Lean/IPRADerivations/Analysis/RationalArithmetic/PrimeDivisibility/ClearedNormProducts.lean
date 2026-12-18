import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.SignedPowers
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedProductRatio
import IPRADerivations.Core.IntCancel

/-! # Cleared local valuations from a product of rational norms

Suppose the individual factors are algebraic and only their norms
are rational. For each factor record its signed local valuation b,
with denominators cleared so that d·b = P·ν(norm). If G^(d·h)
times the e-th power of the product of norms is a local unit, then
−P·h·ν(G) equals e times the sum of the recorded valuations.

Here d can be a relative degree. In particular the factors may live
in a larger field than the scalar that is being compared.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalPrimeFactors (factors)
open RationalPrimeValuation (nonzero value subst_value value_power value_multiply congr_value
  signedPower value_signedPower_unit)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power subst_power power_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {b : ZB}
  {p d P N x y G h e Q i : PTm n}

def clearedValues (f : PTm 2) (b : ZB) (p d P N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (ZT.ofNat (Syn.shift d)*b.val (var 0) (Syn.shift y))
      (ZT.ofNat (Syn.shift P)*value (Syn.shift p) (inst2 f (var 0) (Syn.shift x))))

ipra_subst clearedValues [Syn.shift_subst,Syn.subst_shift,ZT.subst_mul,ZT.subst_ofNat,
  ZB.subst_val,subst_value,subst_inst2]

private theorem cleared_step
    (ih : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat d*b.sum i y) (ZT.ofNat P*total f p i x))
    (pt : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat d*b.val i y) (ZT.ofNat P*value p (inst2 f i x))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat d*b.sum (succ i) y) (ZT.ofNat P*total f p (succ i) x) := by
  ipra_lc [ZB.toZ_sum_succ] ZT.toZ_eq ih + ZT.toZ_eq pt - 𝔞 P*ZT.toZ_eq (total_succ f p i x)

theorem cleared_sum (obs : Γ ⊢[PRAAx] clearedValues f b p d P N x y) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat d*b.sum N y) (ZT.ofNat P*total f p N x) := by
  ipra_induct_upto N using [ZT.subst_mul,ZT.subst_ofNat,subst_total,ZB.subst_sum]
  · apply ZT.derive
    ipra_close [total,ZB.toZ_sum_zero]
  ipra_step [ih,hi] using [ZT.subst_mul,ZT.subst_ofNat,subst_total,ZB.subst_sum]
  have pt := obs.allOpen.wk.wk.impE hi
  simp only [InductTactics.ztShift,ZT.subst_ofNat,Syn.shift] at ih pt ⊢
  exact cleared_step ih pt

theorem nonzero_of_power {a : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (hn : Γ ⊢[PRAAx] nonzero (power a d)) : Γ ⊢[PRAAx] nonzero a := by
  have e : Γ ⊢[PRAAx] d ≐ succ (monus d one) := (eq_add_of_le hd).eqTrans (by ipra_ring)
  have eq : Γ ⊢[PRAAx] power a d ≐ multiply (power a (monus d one)) a := by
    refine Prf.eqTrans ?_ (power_succ _ _)
    exact congrAp2 _ e (.eqRefl _)
  exact (factors _ _ (nonzero_of_rationalEq hn (rationalEq_of_eq eq.eqSymm))).andE₂

theorem product_unit (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] le one e)
    (nz : Γ ⊢[PRAAx] nonzero (multiply (power G (d*h)) (power (product f N x) e)))
    (unit : Γ ⊢[PRAAx] ZT.eq (value p (multiply (power G (d*h)) (power (product f N x) e)))
      (ZT.ofNat zero))
    (obs : Γ ⊢[PRAAx] clearedValues f b p d P N x y) :
    Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h*P)*value p G)) (ZT.ofNat e*b.sum N y) := by
  have fac := factors _ _ nz
  have left := value_power _ _ (d*h) hp (nonzero_of_power (Common.one_le_mul _ _ hd hh) fac.andE₁)
  have reg := regular_of_product (nonzero_of_power he fac.andE₂)
  have right := value_power _ _ e hp (nonzero_of_power he fac.andE₂)
  have full := value_multiply _ _ _ hp fac.andE₁ fac.andE₂
  have prod := value_product hp reg
  apply zt_mul_eq_cancel_nat_left hd
  ipra_lc 𝔞 P*(ZT.toZ_eq full.andE₂ - ZT.toZ_eq unit + ZT.toZ_eq left.andE₂ +
    ZT.toZ_eq right.andE₂ + 𝔞 e*ZT.toZ_eq prod.andE₂) - 𝔞 e*ZT.toZ_eq (cleared_sum obs)

def normIdentity (f : PTm 2) (b : ZB) (p d P N x y G h e Q : PTm n) (l : ZT n) :=
  le one d ⋏ le one h ⋏ le one e ⋏ le one Q ⋏ neg (dvd p Q) ⋏
    rationalEq (multiply (power G (d*h)) (power (product f N x) e))
      (signedPower (natCode Q) l) ⋏ clearedValues f b p d P N x y

theorem of_norm_identity {l : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (test : Γ ⊢[PRAAx] normIdentity f b p d P N x y G h e Q l) :
    Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h*P)*value p G)) (ZT.ofNat e*b.sum N y) := by
  unfold normIdentity at test
  ipra_rcases test as ⟨hd,hh,he,hQ,away,eq,obs⟩
  have u := value_signedPower_unit l hp hQ away
  have v := congr_value _ _ _ hp u.andE₁ eq
  exact product_unit hp hd hh he v.andE₁ (by ipra_lc ZT.toZ_eq v.andE₂ + ZT.toZ_eq u.andE₂) obs

#print axioms cleared_sum
#print axioms nonzero_of_power
#print axioms product_unit
#print axioms of_norm_identity

end LeanProofs.IPRA.Analysis.RationalProductValues
