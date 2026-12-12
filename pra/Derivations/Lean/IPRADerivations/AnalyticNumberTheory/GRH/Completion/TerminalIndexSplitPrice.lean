import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSplit

/-! A single integral multiple of the full powered action gives every
replacement test. In particular the multiplier can include an index
term whose exponent need not be divisible by the power. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (nonzero value value_multiply subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCoordinateMinor (test_of_bound)
open TerminalEffectiveColumns (columns costs)
open TerminalEffectivePrice (due subst_due)
open TerminalIndexedMatrix (same lift trans symm lift_product subst_same subst_lift)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalProfile (operator)
open TerminalNewtonPrefix (subst_zle)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedLocal (weighted)
open TerminalWeightedOrbit (maps subst_maps read)
open TerminalWeightedScalar (matrix row get subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transfer {p c X Y m : PTm n}
    (e : Γ ⊢[PRAAx] same (lift X m) (lift Y m) m) (h : Γ ⊢[PRAAx] matrix p c Y m) :
    Γ ⊢[PRAAx] matrix p c X m := by
  unfold matrix row
  ipra_enter [hi,hj] with [e,h] using [subst_same,subst_lift,subst_matrix]
  exact TerminalWeightedChange.transfer _ _ _ _ ((embed_eq_iff _ _).iffMp
    (TerminalIndexedMatrix.read e hi hj)) (get _ _ _ _ _ _ h hi hj)

theorem join {p c d X U Y m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] factor X U Y m)
    (a : Γ ⊢[PRAAx] matrix p c U m) (b : Γ ⊢[PRAAx] matrix p d Y m) :
    Γ ⊢[PRAAx] matrix p (multiply c d) X m :=
  transfer (trans e (symm (lift_product U Y m))) (TerminalWeightedPower.compose _ _ _ _ _ _ hp a b)

private theorem bound (p c x : PTm n) (d : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] weighted p c x)
    (a : Γ ⊢[PRAAx] zle (d+value p c) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] nonzero x ⟶ zle d (value p x) := by
  have den := denominator_valuation_zero _ _ hp h
  have z : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (multiply c x)) :=
    le_congr ((zero_add _).eqTrans den).eqSymm (.eqRefl _) (zero_le _)
  ipra_enter [nz] with [hp,hc,z,a]
  ipra_zle zsl z + zsl a with -ZT.toZ_eq (value_multiply _ _ _ hp hc nz).andE₂

variable (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

def room (p x c m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  zle (due s P τ h r u G V (var 0) (Syn.shift p) (Syn.shift x) +
    value (Syn.shift p) (Syn.shift c)) (ZT.ofNat zero))

theorem exact_columns (p x c A B Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hc : Γ ⊢[PRAAx] nonzero c)
    (act : Γ ⊢[PRAAx] maps A B Y m)
    (b : Γ ⊢[PRAAx] matrix p c (operator Y m (scalarAt P x)) m)
    (fees : Γ ⊢[PRAAx] room s P τ h r u G V p x c m) :
    Γ ⊢[PRAAx] columns s P τ h r u G V p x B (product (operator A m (scalarAt P x)) B m) m := by
  have a := TerminalWeightedOrbit.powers p A B Y m (scalarAt P x) hp act
  refine .andI hn ?_
  ipra_enter [hi] with [hp,hc,a,b] using [Fermat.subst_prime,subst_nonzero,subst_maps,
    subst_matrix,subst_operator,subst_scalarAt]
  have d := fees.allOpen.wk.impE hi
  unfold costs
  ipra_enter [hj] with [hp,hc,a,b,d,hi] using [Fermat.subst_prime,subst_nonzero,subst_maps,
    subst_matrix,subst_operator,subst_scalarAt,subst_zle,subst_due,subst_value,ZT.subst_add,ZT.subst_ofNat]
  exact test_of_bound _ _ _ _ _ _ _ _ hp hi hj (read a)
    (bound _ _ _ _ hp hc (get _ _ _ _ _ _ b hi hj) d)

#print axioms join
#print axioms exact_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
