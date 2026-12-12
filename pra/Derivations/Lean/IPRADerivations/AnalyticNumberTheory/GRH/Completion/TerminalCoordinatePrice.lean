import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoordinateMinor

/-! Write the target lattice as B times a diagonal of signed prime
powers. An integral coordinate matrix into that lattice pays each
replacement test at its own effective price, including negative prices. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoordinatePrice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix denominator_valuation_zero)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value value_ratio value_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalCoordinateMinor (test_of_bound)
open TerminalEffectiveColumns (columns costs)
open TerminalEffectivePrice (due subst_due)
open TerminalIndexedLattice (at_cell)
open TerminalIndexedMatrix (lift same subst_same subst_lift)
open TerminalLocalDirections (diagonal factor subst_diagonal)
open TerminalNewtonPrefix (subst_zle)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

/-- The local division operator uses inverse exponents. -/
def inverse : ZB :=
  let d := due s P τ h r u G V (var 0) (fstT (var 1)) (sndT (var 1))
  ⟨d.neg,d.pos⟩

def scale (p x m : PTm n) :=
  diagonal (inverse s P τ h r u G V) p m (pairT p x)

ipra_subst scale [subst_diagonal]

theorem price (i p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (-(inverse s P τ h r u G V).val i (pairT p x))
      (due s P τ h r u G V i p x) := by
  change Γ ⊢[PRAAx] ZT.eq (ZT.subst ![i,pairT p x]
    (due s P τ h r u G V (var 0) (fstT (var 1)) (sndT (var 1)))) _
  simp only [subst_due,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair p x,snd_pair p x] using [ZT.subst_eq,subst_due]
  exact ZT.derive rfl

theorem entry (p x m U i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (int : Γ ⊢[PRAAx] integralMatrix p U m) :
    Γ ⊢[PRAAx] nonzero (cell (product (scale s P τ h r u G V p x m) U m) i j) ⟶
      zle (due s P τ h r u G V i p x)
        (value p (cell (product (scale s P τ h r u G V p x m) U m) i j)) := by
  let D := inverse s P τ h r u G V
  let y := pairT p x
  have eq := (RationalGaussianEmbedding.embed_eq_iff _ _).iffMp
    (RationalGaussianEmbedding.embed_congr (TerminalLocalDivision.entry D p m y U i j hi hj))
  have v := denominator_valuation_zero p _ hp (at_cell _ _ _ _ _ int hi hj)
  have z : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (cell U i j)) :=
    le_congr ((zero_add _).eqTrans v).eqSymm (.eqRefl _) (zero_le _)
  have a := value_ratio p (inst2 D.neg i y) (inst2 D.pos i y) hp
  have b := price (Γ := Γ) s P τ h r u G V i p x
  have e : Γ ⊢[PRAAx] ZT.eq (value p (factor D p i y)) (due s P τ h r u G V i p x) :=
    ZT.derive ((ZT.toZ_eq a.andE₂).trans (ZT.toZ_eq b))
  ipra_enter [hn] with [hp,eq,e,z]
  have t := TerminalIndexedFactors.values _ _ _ _ hp hn eq
  ipra_zle zsl z with ZT.toZ_eq t.andE₂.andE₂ + ZT.toZ_eq e

theorem tests (p x B C U m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant B m))
    (int : Γ ⊢[PRAAx] integralMatrix p U m)
    (eq : Γ ⊢[PRAAx] same (lift C m)
      (lift (product B (product (scale s P τ h r u G V p x m) U m) m) m) m) :
    Γ ⊢[PRAAx] columns s P τ h r u G V p x B C m := by
  refine .andI hn ?_
  unfold costs
  ipra_enter [hi,hj] with [hp,int,eq] using [Fermat.subst_prime,subst_integralMatrix,
    subst_same,subst_lift,subst_product,subst_scale,TerminalLocalMinor.subst_test,subst_due]
  exact test_of_bound _ _ _ _ _ _ _ _ hp hi hj eq
    (entry s P τ h r u G V _ _ _ _ _ _ hp hi hj int)

#print axioms price
#print axioms entry
#print axioms tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoordinatePrice
