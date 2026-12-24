import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RationalResidueCorrelation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation

/-! # Translating a residue correlation by a unit

Reindexing the inner sum absorbs the dilation of W. A second
permutation then moves the multiplier t to the outer weight f.
The hypotheses on the test rows stay unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.RationalResidueCorrelation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (dilate dilate_at subst_dilate)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalFiniteSum (sum)
open RationalUnitPermutation (sum_eq_of_unit)
open GaussianRationalPermutationSum (mappedBody)
open GRH.UnitResiduePermutation (mulBody)
open private unpack multiplier modulus mapped_at from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalUnitPermutation

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t : PTm n}

private theorem translate_index (t u a : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] rem (u*rem (t*a) N) N ≐ rem (rem (t*u) N*a) N := by
  have hp := Common.pos_of_two_le hN
  exact ipra_chain [
    Division.rem_mul_congr_all (.eqRefl (rem u N)) (Division.rem_idempotent (x := t*a) hp),
    congrAp2 remF ((mul_assoc u t a).eqSymm.eqTrans (congrMul (mul_comm u t) (.eqRefl a))) (.eqRefl N),
    ← Division.rem_mul_congr_all (Division.rem_idempotent (x := t*u) hp) (.eqRefl (rem a N))]

/-- C(PₜW,V,[tu]) = C(W,V,u), for arbitrary u and unit t. -/
theorem correlation_translate (W V u : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (ht : Γ ⊢[PRAAx] gcd t N ≐ one) :
    Γ ⊢[PRAAx] correlation N (dilate N t W) V (rem (t*u) N) ≐ correlation N W V u := by
  unfold correlation applyRow RationalFiniteFubini.row
  refine (sum_eq_of_unit _ _ N t _ _ hN ht ?_).eqSymm
  ipra_bind a ha with [hN] shifting [N,t,W,V,u] using [subst_pairT,subst_params,subst_dilate,rem]
  simp only [← GaussianRationalFubini.row_body_at]
  exact ipra_chain [
    correlation_at N' W' V' u' (rem (t'*a) N'),
    multiply_congr (dilate_at t' W' ha).eqSymm
      (entry_congr (.eqRefl V') (translate_index t' u' a hN)),
    ← correlation_at N' (dilate N' t' W') V' (rem (t'*u') N') a]

/-- An arbitrary program for the weighted translated correlations sums to zero. -/
theorem translated_vanishing (f g : PTm 2) (N W V x y t : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (ht : Γ ⊢[PRAAx] gcd t N ≐ one)
    (tests : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      applyRow f (Syn.shift N) (Syn.shift V) (var 0) (Syn.shift x) ≐ scalarZero))
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 g (var 0) (Syn.shift y) ≐
        multiply (inst2 f (rem (Syn.shift t * var 0) (Syn.shift N)) (Syn.shift x))
          (correlation (Syn.shift N) (Syn.shift W) (Syn.shift V) (var 0)))) :
    Γ ⊢[PRAAx] sum g N y ≐ scalarZero := by
  refine (sum_eq_of_unit (body f entries) g N t (payload N (dilate N t W) V x) y hN ht ?_).eqSymm.eqTrans
    (weighted_zero f N (dilate N t W) V x tests)
  ipra_bind u hu with [hN,ht] shifting [N,t,W,V,x] using [subst_payload,subst_dilate,↓Gcd.subst_gcd]
  exact ipra_chain [
    body_at f entries N' (dilate N' t' W') V' x' (rem (t'*u) N'),
    multiply_congr (.eqRefl _) (correlation_translate W' V' u hN ht),
    ← terms.allOpen.wk.impE hu]

/-- Reuse the index substitution of the unit permutation on the outer weight. -/
def translatedBody (f : PTm 2) :=
  body (mappedBody (unpack f) (mulBody multiplier modulus)) entries

def translatedPayload (N W V x t : PTm n) := payload N W V (params t N x)
ipra_subst translatedPayload [subst_payload,subst_params]

theorem translated_at (f : PTm 2) (N W V x t u : PTm n) :
    Γ ⊢[PRAAx] inst2 (translatedBody f) u (translatedPayload N W V x t) ≐
      multiply (inst2 f (rem (t*u) N) x) (correlation N W V u) :=
  (body_at (mappedBody (unpack f) (mulBody multiplier modulus)) entries
    N W V (params t N x) u).eqTrans (multiply_congr (mapped_at f N t x u) (.eqRefl _))

theorem translated_weighted_zero (f : PTm 2) (N W V x t : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (ht : Γ ⊢[PRAAx] gcd t N ≐ one)
    (tests : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      applyRow f (Syn.shift N) (Syn.shift V) (var 0) (Syn.shift x) ≐ scalarZero)) :
    Γ ⊢[PRAAx] sum (translatedBody f) N (translatedPayload N W V x t) ≐ scalarZero := by
  refine translated_vanishing f _ N W V x _ t hN ht tests ?_
  ipra_bind u _hu shifting [N,t,W,V,x] using [subst_translatedPayload]
  exact translated_at f N' W' V' x' t' u

#print axioms correlation_translate
#print axioms translated_vanishing
#print axioms translated_at
#print axioms translated_weighted_zero

end LeanProofs.IPRA.AnalyticNumberTheory.RationalResidueCorrelation
