import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds
import IPRADerivations.Core.ProdLemmas

/-! # A finite product of local Euler factors

For place norms Qw at least two, form (∏ Qw)^(r t) times the product
of 1 − Qw^(−i) over all places and t < i ≤ t+r. Every factor is
nonzero. A prime not dividing any place norm sees a nonnegative
valuation, since only powers of the norms occur in denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalTwistFactor

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (prime_dvd_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_congr)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_normalize integral_product
  integral_multiply integralTerms)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalPrimeValuation (nonzero subst_nonzero value value_multiply value_of_representation
  value_nonnegative_of_integral)
open RationalProductValues (regular value_product)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q : PTm 2} {p q N x : PTm n}

def norms (Q : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le two (inst2 Q (var 0) (Syn.shift x)))

def away (Q : PTm 2) (p N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (dvd (Syn.shift p) (inst2 Q (var 0) (Syn.shift x))))

/-- The factor with exponent k+1, written as (q^(k+1) − 1)/q^(k+1). -/
def factor (q k : PTm n) :=
  let d := pw q (succ k)
  normalize (ZT.ofNat (pred d)) d

def factorBody : PTm 2 := factor (fstT (var 1)) (sndT (var 1)+var 0)

def place (q r t : PTm n) := product factorBody r (pairT q t)

def placeBody (Q : PTm 2) : PTm 2 :=
  place (inst2 Q (var 0) (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def twistFactor (Q : PTm 2) (N x r t : PTm n) :=
  multiply (natCode (pw (ap2 (prodF Q) N x) (r*t))) (product (placeBody Q) N (pairT x (pairT r t)))

ipra_subst norms [Syn.subst_shift,Syn.shift_subst,subst_inst2,two]
ipra_subst away [Syn.subst_shift,Syn.shift_subst,subst_inst2,dvd]
ipra_subst factor [subst_normalize,ZT.subst_ofNat]
ipra_subst place [subst_product,subst_pairT]
ipra_subst twistFactor [subst_multiply,subst_natCode,subst_product,subst_pairT]

theorem factor_at (q t j : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody j (pairT q t) ≐ factor q (t+j) := by
  unfold factorBody
  rw [inst2,subst_factor]
  simp only [subst_fstT,subst_sndT,PTm.subst_add,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_factor]

theorem place_at (Q : PTm 2) (x r t w : PTm n) :
    Γ ⊢[PRAAx] inst2 (placeBody Q) w (pairT x (pairT r t)) ≐ place (inst2 Q w x) r t := by
  unfold placeBody
  rw [inst2,subst_place]
  simp only [subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_place,subst_inst2]

private theorem nz_ratio {a d : PTm n} (ha : Γ ⊢[PRAAx] le one a)
    (hd : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] nonzero (normalize (ZT.ofNat a) d) :=
  (value_of_representation _ _ _ _ prime_two
    (le_congr (.eqRefl _) (zabs_ofNat _).eqSymm ha) hd (normalize_preserves_value _ _ hd)).andE₁

theorem factor_nonzero (k : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] nonzero (factor q k) := by
  have h : Γ ⊢[PRAAx] le two (pw q (succ k)) := le_trans hq (le_base_pw (Common.one_le_succ k))
  exact nz_ratio (Common.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_two_le h) h))
    (le_trans Common.one_le_two h)

theorem factor_integral (k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] neg (dvd p q)) : Γ ⊢[PRAAx] integral p (factor q k) :=
  integral_normalize _ _ _ hp (pw_one_le (le_trans Common.one_le_two hq) _)
    (.impI (ha.wk.impE (prime_dvd_pw hp.wk Prf.hyp0)))

theorem place_nonzero (r t : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] nonzero (place q r t) := by
  refine (value_product prime_two (f := factorBody) (N := r) (x := pairT q t) ?_).andE₁
  unfold regular
  ipra_enter [_hi] with [hq] using [subst_pairT,two]
  ipra_rw [factor_at] using [subst_nonzero]
  exact factor_nonzero _ hq

theorem place_integral (r t : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] neg (dvd p q)) : Γ ⊢[PRAAx] integral p (place q r t) := by
  refine integral_product factorBody p (pairT q t) r hp ?_
  unfold integralTerms
  ipra_enter [_hi] with [hp,hq,ha] using [subst_prime,subst_pairT,two,dvd]
  ipra_rw [factor_at] using [subst_integral]
  exact factor_integral _ hp hq ha

theorem empty (Q : PTm 2) (x r t : PTm n) :
    Γ ⊢[PRAAx] twistFactor Q zero x r t ≐ scalarOne := by
  have e := (congrAp2 (Γ := Γ) powF (.eqRefl (r*t)) (prod_zero Q x)).eqTrans (pw_base_one _)
  exact (multiply_congr (natCode_congr e) (product_zero _ _)).eqTrans
    ((natCode_multiply one one).eqTrans (natCode_congr (one_mul one)))

theorem nonzero_twist (r t : PTm n) (hn : Γ ⊢[PRAAx] norms Q N x) :
    Γ ⊢[PRAAx] nonzero (twistFactor Q N x r t) := by
  have h : Γ ⊢[PRAAx] le one (ap2 (prodF Q) N x) := by
    apply prod_one_le_bounded
    ipra_enter [hi]
    exact le_trans Common.one_le_two (hn.allOpen.wk.impE hi)
  have d := nz_ratio (pw_one_le h (r*t)) (le_refl one)
  refine (value_multiply _ _ _ prime_two d
    (value_product prime_two (f := placeBody Q) (N := N) (x := pairT x (pairT r t)) ?_).andE₁).andE₁
  unfold regular
  ipra_enter [hi] using [subst_pairT]
  ipra_rw [place_at] using [subst_nonzero]
  exact place_nonzero _ _ (hn.allOpen.wk.impE hi)

theorem integral_twist (r t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] norms Q N x) (ha : Γ ⊢[PRAAx] away Q p N x) :
    Γ ⊢[PRAAx] integral p (twistFactor Q N x r t) := by
  refine integral_multiply _ _ _ hp (integral_normalize _ _ _ hp (le_refl one) (not_dvd_one hp.andE₁))
    (integral_product (placeBody Q) p (pairT x (pairT r t)) N hp ?_)
  unfold integralTerms
  ipra_enter [hi] with [hp] using [subst_pairT,subst_prime]
  ipra_rw [place_at] using [subst_integral]
  exact place_integral _ _ hp (hn.allOpen.wk.impE hi) (ha.allOpen.wk.impE hi)

theorem ordinary (r t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] norms Q N x) (ha : Γ ⊢[PRAAx] away Q p N x) :
    let a := twistFactor Q N x r t
    Γ ⊢[PRAAx] nonzero a ⋏ zle (ZT.ofNat zero) (value p a) :=
  .andI (nonzero_twist r t hn) (value_nonnegative_of_integral hp (integral_twist r t hp hn ha))

#print axioms factor_at
#print axioms place_at
#print axioms factor_nonzero
#print axioms factor_integral
#print axioms place_nonzero
#print axioms place_integral
#print axioms empty
#print axioms nonzero_twist
#print axioms integral_twist
#print axioms ordinary

end LeanProofs.IPRA.Analysis.RationalTwistFactor
