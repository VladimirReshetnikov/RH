import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFinitePart
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedRatios

/-! # Restrict a row of rational multipliers to a set of primes

Pair the cutoff with the input parameter. This gives a regular
row with integral tail, preserving all local charge estimates below
the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalFinitePart

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integralTerms subst_integral)
open RationalDivision (divide)
open RationalPrimeValuation (integralFactors nonzero subst_nonzero value value_multiply subst_value)
open RationalPrimeValuationOrder (value_divide)
open RationalProductValues (charges regular subst_regular regular_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g h : PTm 2} {R : ZB} {p N m S x y u z : PTm n}

def family (h : PTm 2) : PTm 2 :=
  part (fstT (var 1)) (inst2 h (var 0) (sndT (var 1)))

theorem entry (h : PTm 2) (i N u : PTm n) :
    Γ ⊢[PRAAx] inst2 (family h) i (pairT N u) ≐ part N (inst2 h i u) := by
  unfold family
  rw [inst2,subst_part]
  simp only [subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_part]

theorem regular_family (h : PTm 2) (m N u : PTm n) :
    Γ ⊢[PRAAx] regular (family h) m (pairT N u) := by
  unfold regular
  ipra_enter [_hi] using [subst_pairT]
  ipra_rw [entry] using [subst_nonzero]
  exact live _ _

theorem integral_family (h : PTm 2) (m N u : PTm n) :
    Γ ⊢[PRAAx] integralFactors (family h) m (pairT N u) N := by
  unfold integralFactors integralTerms
  ipra_enter [hp,hn] using [subst_pairT]
  ipra_enter [_hi] with [hp,hn] using [subst_prime,subst_pairT]
  ipra_rw [entry] using [subst_integral]
  exact integral_part _ hp hn

theorem value_with (N : PTm n) {a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] lt p N) (ha : Γ ⊢[PRAAx] nonzero a) (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] ZT.eq (value p (multiply a (part N x))) (value p (multiply a x)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (value_multiply p _ _ hp ha (live N x)).andE₂,
    ZT.toZ_eq (value_multiply p _ _ hp ha hx).andE₂,ZT.toZ_add,ZT.toZ_add,
    ZT.toZ_eq (value_part x hp hn)]

theorem charges_family (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] lt p N)
    (hf : Γ ⊢[PRAAx] regular f m x) (hg : Γ ⊢[PRAAx] regular g m y)
    (hh : Γ ⊢[PRAAx] regular h m u) (cost : Γ ⊢[PRAAx] charges f g h R p m S x y u z) :
    Γ ⊢[PRAAx] charges f g (family h) R p m S x y (pairT N u) z := by
  unfold charges
  ipra_enter [hi] with [hp,hn,hf,hg,hh] using [subst_prime,subst_regular,subst_pairT]
  have d := (value_divide _ _ _ hp (regular_at hf hi) (regular_at hg hi)).andE₁
  have e := value_with _ hp hn d (regular_at hh hi)
  ipra_rw [entry] using [subst_multiply,subst_value,ZT.subst_mul,ZT.subst_neg,SignedBlocks.subst_zle]
  exact PolynomialBisection.zle_congr (by simp only [Syn.shift,ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_eq e]) rfl
    (cost.allOpen.wk.impE hi)

#print axioms regular_family
#print axioms integral_family
#print axioms charges_family

end LeanProofs.IPRA.Analysis.RationalFinitePart
