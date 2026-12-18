import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmComparison
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPower
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight

/-! # A signed logarithmic height bound with a common multiplier

The number to which the product formula applies is fixed across all
primes. The factor multiplied into it may vary with the prime. After
subtracting that factor's valuation, use the resulting signed caps
directly, with no rounding of either logarithmic bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalLogarithmRate (under under_nonnegative under_scalar_power product)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value value_multiply)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q y p T N S m D : PTm n} {a b fee e : ZT n}

theorem remove_factor (hp : Γ ⊢[PRAAx] prime p)
    (bound : Γ ⊢[PRAAx] nonzero (multiply y q) ⋏ zle fee (value p (multiply y q)))
    (cost : Γ ⊢[PRAAx] zle (ZT.ofNat S * (value p y - fee)) e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p q)) e := by
  have nz := (nonzero_multiply_iff y q).iffMp bound.andE₁
  have eq := (value_multiply p y q hp nz.andE₁ nz.andE₂).andE₂
  ipra_zle 𝔞 S * zsl bound.andE₂ + zsl cost with -𝔞 S * ZT.toZ_eq eq

def familyRow (p q y S m T : PTm n) (fee : ZT n) :=
  (nonzero (multiply y q) ⋏ zle fee (value p (multiply y q))) ⋏
    zle (ZT.ofNat S * (value p y - fee)) (ZT.ofNat m * signedCap T p)

ipra_subst familyRow [subst_nonzero,subst_multiply,subst_value,subst_signedCap,ZT.subst_mul,
  ZT.subst_ofNat,ZT.subst_sub]

def familyBounds (Y : PTm 2) (f : ZB) (x T N q S m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    familyRow (var 0) (Syn.shift q) (inst2 Y (var 0) (Syn.shift x))
      (Syn.shift S) (Syn.shift m) (Syn.shift T) (f.val (var 0) (Syn.shift x)))

ipra_subst familyBounds [Syn.subst_shift,Syn.shift_subst,subst_familyRow,subst_inst2,ZB.subst_val]

theorem family_at {Y : PTm 2} {f : ZB} {x : PTm n}
    (h : Γ ⊢[PRAAx] familyBounds Y f x T N q S m)
    (hi : Γ ⊢[PRAAx] lt p N) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] familyRow p q (inst2 Y p x) S m T (f.val p x) := by
  ipra_elim h at p with [hi,hp] using [familyBounds,subst_familyRow,subst_inst2,ZB.subst_val]

theorem signed_of_family {Y : PTm 2} {f : ZB} {x : PTm n}
    (h : Γ ⊢[PRAAx] familyBounds Y f x T N q S m) :
    Γ ⊢[PRAAx] signedBounds T N q S m := by
  unfold signedBounds
  ipra_enter [hi,hp]
  have row := (h.allOpen.wk.wk.impE hi).impE hp
  exact remove_factor hp row.andE₁ row.andE₂

def finitePrice (T N m D : PTm n) (b : ZT n) :=
  let P := powerCaps T N m
  under (numeratorProduct P N) (denominatorProduct P N) D b

ipra_subst finitePrice [RationalLogarithmRate.subst_under,subst_numeratorProduct,
  subst_denominatorProduct,subst_powerCaps]

theorem signed_log_height (hd : Γ ⊢[PRAAx] le one D)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (power q S)) N)
    (places : Γ ⊢[PRAAx] signedBounds T N q S m)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a)
    (finite : Γ ⊢[PRAAx] finitePrice T N m D b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat S*a + b) := by
  have h := signed_rational_height q T N S m (zabs (numeratorOf (power q S)))
    (denominatorOf (power q S)) arch.andE₁.andE₁ cover places
    (le_congr (mul_comm _ _) (.eqRefl _) (le_refl _))
  exact under_nonnegative hd h (product hd (under_scalar_power S hd arch) finite)

#print axioms remove_factor
#print axioms family_at
#print axioms signed_of_family
#print axioms signed_log_height

end LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
