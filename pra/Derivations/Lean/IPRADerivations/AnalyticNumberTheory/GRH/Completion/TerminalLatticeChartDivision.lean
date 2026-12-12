import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartVolume

/-! Divide a signed rational defect by its signed determinant.
The only valuation comparison needed is for nonzero defects. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_sq)
open Primes (prime)
open RationalAlgebra (positive_product multiply_congr multiply_associative)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalGaussianEmbedding (scalarOne embed_eq_iff embed_congr)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (wellFormed normalize_well_formed denominator_positive)
open RationalPrimeValuation (nonzero value value_multiply congr_value subst_nonzero subst_value)
open RationalRepresentations (represents_multiply represents_self)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open TerminalIndexedValuation (integral_of_nonnegative)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reciprocal (d : PTm n) := normalize (numeratorOf d * ZT.ofNat (denominatorOf d))
  (zabs (numeratorOf d) * zabs (numeratorOf d))
def divide (x d : PTm n) := RationalArithmetic.multiply (reciprocal d) x
def covered (p d x : PTm n) := nonzero x ⟶ zle (RationalPrimeValuation.value p d) (RationalPrimeValuation.value p x)

ipra_subst reciprocal [subst_normalize,subst_zabs,subst_numeratorOf,subst_denominatorOf]
ipra_subst divide [subst_multiply,subst_reciprocal]
ipra_subst covered [subst_nonzero,subst_zle,subst_value]

private theorem squares (a : ZT n) (D : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((a*(a*ZT.ofNat D))*ZT.ofNat one)
       (ZT.ofNat one*ZT.ofNat (D*(zabs a*zabs a))) := by
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one]
  rw [Q.mk_mul,map_mul,zabs_sq]
  ring

theorem invert (d : PTm n) (hd : Γ ⊢[PRAAx] nonzero d) :
    Γ ⊢[PRAAx] RationalArithmetic.multiply d (reciprocal d) ≐ scalarOne := by
  have h : Γ ⊢[PRAAx] le one (zabs (numeratorOf d) * zabs (numeratorOf d)) := positive_product hd hd
  have e := represents_multiply _ _ _ _ _ _ (represents_self (Γ := Γ) d)
    (normalize_preserves_value (numeratorOf d * ZT.ofNat (denominatorOf d)) _ h)
  exact RationalFiniteSum.canonical_equal (RationalArithmetic.multiply d (reciprocal d)) scalarOne _ (ZT.ofNat one)
    _ one (multiply_guard _ _) (normalize_well_formed (ZT.ofNat one) one (le_refl one)) e
    (normalize_preserves_value (ZT.ofNat one) one (le_refl one))
    (positive_product (denominator_positive d) h) (le_refl one) (squares _ _)

theorem cancel (x d : PTm n) (hd : Γ ⊢[PRAAx] nonzero d) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] RationalArithmetic.multiply d (divide x d) ≐ x := by
  refine (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (invert _ hd) (.eqRefl _)).eqTrans ?_)
  exact RationalPolynomialBuffersGaussianEmbedding.canonical_equal_of_embedding _ _
    (multiply_guard _ _) hx ((RationalGaussianEmbedding.embed_multiply _ _).eqTrans
      ((GaussianRationalSyntheticDivision.qmul_congr RationalGaussianEmbedding.embed_one
        (.eqRefl _)).eqTrans (GaussianPolynomialDeterminantTerms.one_mul_canonical _
          (RationalGaussianEmbedding.embed_canonical _))))

theorem divide_integral (p d x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] nonzero d) (hx : Γ ⊢[PRAAx] wellFormed x) (h : Γ ⊢[PRAAx] covered p d x) :
    Γ ⊢[PRAAx] integral p (divide x d) := by
  apply integral_of_nonnegative p (divide x d) hp (multiply_guard _ _)
  ipra_enter [hn] with [hp,hd,hx,h]
  have v := value_multiply p d (divide x d) hp hd hn
  have e := (embed_eq_iff _ _).iffMp (embed_congr (cancel _ _ hd hx).eqSymm)
  have u := congr_value p x (RationalArithmetic.multiply d (divide x d)) hp v.andE₁ e
  ipra_zle zsl (h.impE u.andE₁) with -ZT.toZ_eq u.andE₂ - ZT.toZ_eq v.andE₂

#print axioms invert
#print axioms cancel
#print axioms divide_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
