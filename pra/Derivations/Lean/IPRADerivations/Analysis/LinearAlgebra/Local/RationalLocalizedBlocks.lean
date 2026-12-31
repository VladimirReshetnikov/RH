import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalization
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeBlockEntries

/-! # Localizing matrices in the regular representation

Each block is multiplication by its value at the unit. It suffices
to test that column at all prime ideals above p, with a separate
denominator allowed for each entry and each prime ideal. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.Table (subst_cell)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_at subst_isBlockAlgMat)
open RationalBlockSchur (blk blk_at subst_blk)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData)
open RationalKroneckerProduct (kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (floor_of_equal subst_atLeast)
open RationalStarAlgebraTraceForm (algCoords subst_algCoords)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D X U V i j : PTm n}

def localizedBlocks (p E a h X U V : PTm n) :=
  let s := fun t : PTm n => Syn.shift (Syn.shift t)
  Fm.all (lt (var 0) (Syn.shift U) ⟶ Fm.all (lt (var 0) (s V) ⟶
    allLocalized (s p) (s E) (s a) (s h)
      (algCoords (blk (s X) (var 1) (var 0) (s h)) (s a) (s h))))

ipra_subst localizedBlocks [subst_allLocalized,subst_algCoords,subst_blk,subst_up_shift]

theorem localizedBlocks_at (t : Γ ⊢[PRAAx] localizedBlocks p E a h X U V)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] allLocalized p E a h (algCoords (blk X i j h) a h) := by
  ipra_elim t at i with [hi] using [localizedBlocks,subst_allLocalized,subst_algCoords,
    subst_blk,subst_up_shift] at j with [hj] using [subst_allLocalized,subst_algCoords,subst_blk]

theorem localizedBlocks_of_integral (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ix : Γ ⊢[PRAAx] integralRect p X (U*h) (V*h)) :
    Γ ⊢[PRAAx] localizedBlocks p E a h X U V := by
  unfold localizedBlocks
  ipra_enter [hi,hj] with [hp,ord,ix] using [subst_prime,subst_orderData,subst_integralRect,
    subst_allLocalized,subst_algCoords,subst_blk]
  exact allLocalized_of_integral hp ord (integralRect_matMul _ _ _ _ _ _ hp
    (integralRect_blk ix hi hj) (integral_of_integer hp ord.andE₂.andE₂.andE₁))

theorem bound_of_localizedBlocks (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a U V h X) (t : Γ ⊢[PRAAx] localizedBlocks p E a h X U V) :
    Γ ⊢[PRAAx] bound p X (U*h) (V*h) (ZT.ofNat zero) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,ord,reg,t] using [subst_prime,subst_orderData,
    subst_isBlockAlgMat,subst_localizedBlocks,subst_cell,subst_atLeast]
  ipra_scope [i,j] _ _
  have hr := kron_quo_lt hi
  have hc := kron_quo_lt hj
  have coord := integral_of_allLocalized hp ord (wellFormedRect_matMul _ _ _ _ _)
    (localizedBlocks_at t hr hc)
  have part := regular_bound hp ord.andE₂.andE₁ (isBlockAlgMat_at reg hr hc) (of_integral hp coord)
  have di := div_mod_at (x := i) (lt_factor_right hi)
  have dj := div_mod_at (x := j) (lt_factor_right hj)
  have ri := di.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have cj := dj.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  refine floor_of_equal _ _ _ _ hp ?_ (cell_bound part di.andE₂ dj.andE₂)
  exact rationalEq_of_eq ((cell_congr (.eqRefl _) ri cj).eqTrans
    (blk_at _ _ _ _ _ _ di.andE₂ dj.andE₂).eqSymm)

theorem integral_of_localizedBlocks (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a U V h X)
    (wf : Γ ⊢[PRAAx] wellFormedRect X (U*h) (V*h))
    (t : Γ ⊢[PRAAx] localizedBlocks p E a h X U V) :
    Γ ⊢[PRAAx] integralRect p X (U*h) (V*h) :=
  integral_of_bound hp wf (bound_of_localizedBlocks hp ord reg t)

#print axioms subst_localizedBlocks
#print axioms localizedBlocks_at
#print axioms localizedBlocks_of_integral
#print axioms integral_of_localizedBlocks

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
