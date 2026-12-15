import IPRADerivations.Algebra.FiniteSeries.RationalRootIntegral
import IPRADerivations.Algebra.FiniteSeries.WordProjection
import IPRADerivations.Algebra.FiniteSeries.WordHead
import IPRADerivations.Algebra.FiniteSeries.Associativity

/-! # Packing rational inputs and evaluating each word at a root

Start with one rational value per exponent word. The rational series
places each value in the matching degree block. The modular input table
is still indexed by the exponent word alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalWordBody : PTm 2 :=
  let a := fstT (var 1)
  let e := rem (var 0) (wordBlock (fstT a) (sndT a))
  select (eqb (inst2 wordMask (var 0) a) zero) scalarZero (entry (sndT (var 1)) e)

def rationalWordTable (d U A : PTm n) :=
  sequence rationalWordBody (wordLength d U) (pairT (pairT d U) A)
ipra_subst rationalWordTable [subst_sequence,subst_wordLength]

theorem rational_word_at (d U A i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (rationalWordTable d U A) i ≐
      select (eqb (inst2 wordMask i (pairT d U)) zero) scalarZero (entry A (rem i (wordBlock d U))) := by
  refine (sequence_decode rationalWordBody hi).eqTrans ?_
  ipra_rw [word_mask_at d U i] using [subst_select,subst_eqb]
  ipra_eval [rationalWordBody,subst_select,subst_eqb,subst_inst2,subst_scalarZero,subst_entry,rem,subst_wordBlock]

open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral integral_multiply)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (nat_integral)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

/-- Every evaluation of a degree-zero word reads the same constant
coefficient. An arbitrary natural multiplier preserves integrality. -/
theorem integral_word_constant (G : PTm 2) (p q d L e k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] word d L e k)
    (hk : Γ ⊢[PRAAx] k ≐ zero) (h : Γ ⊢[PRAAx] integral p (inst2 G zero x)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode q) (inst2 G e x)) := by
  have he := word_zero_degree d L e (.andI w.andE₁ (w.andE₂.eqTrans hk))
  exact integral_multiply _ _ _ hp (nat_integral _ _ hp)
    (integral_congr _ (congrInst2 G he (.eqRefl x)) h)

variable [Coefficients]

def integralWordBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let u := sndT (sndT (var 1))
  let j := wordDegree (fstT c) (sndT c) (var 0)
  integralRootAt (fstT (fstT a)) (sndT (fstT a)) (sndT a) (fstT b) (sndT b)
    (fstT u) j (entry (sndT u) (var 0))

def integralWordTable (p k F R S X d U A : PTm n) :=
  sequence integralWordBody (wordBlock d U) (tripleData (pairT p k) F R S d U X A)
omit [Coefficients] in
ipra_subst integralWordTable [subst_sequence,subst_wordBlock,subst_tripleData]

theorem integral_word_at (p k F R S X d U A e : PTm n) (he : Γ ⊢[PRAAx] lt e (wordBlock d U)) :
    Γ ⊢[PRAAx] entry (integralWordTable p k F R S X d U A) e ≐
      integralRootAt p k F R S X (wordDegree d U e) (entry A e) := by
  refine (sequence_decode integralWordBody he).eqTrans ?_
  ipra_eval [integralWordBody,tripleData,subst_integralRootAt,subst_wordDegree,subst_entry]

#print axioms integral_word_constant
#print axioms rational_word_at
#print axioms integral_word_at

end LeanProofs.IPRA.Algebra.FiniteSeries
